/-
What a program does (docs/spec chapters 4 and 5): a function from a world to a world.

- Every value that an expression gives is held until its statement ends (`keep`), and every
  place that takes a value holds it as well. An object dies when its last holder lets go,
  and nothing here says so again. What is put into a new value is taken over by it.
- A program error is logged where it happens and then leaves every statement and function on
  its way, each of which lets go of what it holds.
- The evaluation of a body goes down the tree, and `Env.enter` only names the next body
  (`Env.body`), so no rule needs a measure. `Program.enter` goes into it.

What is not of the slice, or not legal, ends a run with `Out.later`, which no comparison takes
for a result. The state is touched only by the operations of `Meaning.Act`.
-/
import Meaning.Program
import Meaning.Method

namespace Meaning
open CoreK (Value)
open Types (Ty DeclId ClassRef NameId)

/-! ## Values -/

/-- §3.1.1.2a §3.1.1.2c §3.1.1.5 -/
def widen : Ty → Ty → Value → Value
  | .builtin .int, .builtin .float, .int n => .float (Ops.floatOfInt n).toBits
  | _, .builtin .string, .text _ s => .text .string s
  | _, .builtin .stringName, .text _ s => .text .name s
  | _, .builtin .nodePath, .text _ s => .text .path s
  | _, .variant, v => .variant (bare v)
  | _, _, v => v

/-- §3.1.1.3a `f` on what lies inside `n` layers, if they are all there. -/
def inside (f : Value → Value) : Nat → Value → Value
  | 0, v => f v
  | n + 1, .arm "Some" (.pair v .unit) => some_ (inside f n v)
  | _, v => v

/-- §3.1.1 §3.1.1.1 §3.1.1.3b `s ⇒ t` on a value, where it is legal. The types alone say what happens. -/
def convert (s t : Ty) (v : Value) : Value :=
  if t.peel.1 < s.peel.1 then
    -- §3.1.1.5: `T?` to a `Variant`, where `None` is `NIL`.
    match v with
    | .arm "Some" (.pair x .unit) => .variant (bare x)
    | _ => .variant .unit
  else
    let v := inside (widen s.peel.2 t.peel.2) s.peel.1 v
    (List.range (t.peel.1 - s.peel.1)).foldl (fun v _ => some_ v) v

/-- §1.3.2a §1.3.2b §1.3.2c §1.3.2d §1.3.2e §3.2.1g1 -/
def literal (l : Syntax.Literal) (t : Ty) : Value :=
  match l with
  | .int n => .int n
  | .twoTo63 => .int Int64.minValue
  | .float bits => .float bits
  | .string s => .text .string s
  | .stringName s => .text .name s
  | .nodePath s => .text .path s
  | .bool b => .bool b
  | .null | .none => if t == .variant then .variant .unit else none_

/-- §4.4.2h `a < b`. -/
def less (loc : At) (a b : Value) : M Bool := do
  let w ← world
  let some r := w.less w.deep [] a b | fault "CyclicOrder" loc
  return r

/-- §3.5.1a §3.5.1c §3.5.1e3 §4.4.1a §4.4.1b §4.4.1e §4.4.2 An operator on operands of the types of its row, `s` and `t`. -/
def operate (loc : At) (op : SyntaxKinds.BinaryOp) (s t : Ty) (a b : Value) : M Value := do
  let float (f : Float → Float → Float) (x y : UInt64) : M Value := return .float (f (.ofBits x) (.ofBits y)).toBits
  let lessOrEqual (s t : Ty) (a b : Value) : M Value := do
    return .bool ((← less loc a b) || (← world).equal s t a b)
  match op, a, b with
  | .add, .int m, .int n => return .int (Ops.addInt m n)
  | .subtract, .int m, .int n => return .int (Ops.subInt m n)
  | .multiply, .int m, .int n => return .int (Ops.mulInt m n)
  | .divide, .int m, .int n => if n == 0 then fault "IntDivByZero" loc else return .int (Ops.divInt m n)
  | .modulo, .int m, .int n => if n == 0 then fault "IntDivByZero" loc else return .int (Ops.modInt m n)
  | .power, .int m, .int n => if n < 0 && m == 0 then fault "IntPowNegative" loc else return .int (Ops.powInt m n)
  | .add, .float x, .float y => float Ops.addFloat x y
  | .subtract, .float x, .float y => float Ops.subFloat x y
  | .multiply, .float x, .float y => float Ops.mulFloat x y
  | .divide, .float x, .float y => float Ops.divFloat x y
  | .power, .float x, .float y => float (· ^ ·) x y
  | .bitAnd, .int m, .int n => return .int (Ops.bitAnd m n)
  | .bitOr, .int m, .int n => return .int (Ops.bitOr m n)
  | .bitXor, .int m, .int n => return .int (Ops.bitXor m n)
  | .shiftLeft, .int m, .int n => if 0 ≤ n && n < 64 then return .int (Ops.shiftLeft m n) else fault "ShiftRange" loc
  | .shiftRight, .int m, .int n => if 0 ≤ n && n < 64 then return .int (Ops.shiftRight m n) else fault "ShiftRange" loc
  | .add, .text _ s, .text _ t => return .text .string (s ++ t)
  | .add, a, b => do
    let w ← world
    let (some xs, some ys) := (w.array? a, w.array? b) | later "operator"
    fromWorld (·.newBox (.array (xs ++ ys)) s)
  | .equal, a, b => return .bool ((← world).equal s t a b)
  | .notEqual, a, b => return .bool !((← world).equal s t a b)
  | .less, a, b => return .bool (← less loc a b)
  | .greater, a, b => return .bool (← less loc b a)
  | .lessEqual, a, b => lessOrEqual s t a b
  | .greaterEqual, a, b => lessOrEqual t s b a
  | _, _, _ => later "operator"

/-- §3.5.1a §3.5.1c §3.5.1d -/
def operateOne (op : SyntaxKinds.UnaryOp) (v : Value) : M Value :=
  match op, v with
  | .plus, v => return v
  | .negate, .int n => return .int (Ops.negInt n)
  | .negate, .float bits => return .float (Ops.negFloat (.ofBits bits)).toBits
  | .bitNot, .int n => return .int (Ops.bitNot n)
  | .not, .bool b => return .bool !b
  | _, _ => later "operator"

/-! ## Bodies -/

/-- §4.1.1.1b -/
structure Env where
  program : Program

/-- §4.3.1.2d The result comes with one hold, which the caller takes over. -/
def Env.enter (_ : Env) : (what : Enter) → M what.Gives := goInto

/-- §2.3.4 -/
def Program.func (p : Program) (m : Member) : M Func := do
  let some f := (p.class? m.of).bind (·.func? m.name) | later "no such function"
  return f

/-- §5.2.1a §5.2.1b -/
def Env.setup (E : Env) (loc : At) (of : DeclId) : M Unit := do
  let some c := E.program.class? of | later "no such class"
  let _ ← E.enter (.setup loc c)

/-- §2.6.3.2 §5.1.1.1 The function that a method means on an object: the nearest from its own class on. -/
def Env.dispatch (E : Env) (object : Value) (m : Member) : M Func := do
  let some o := (World.object? object).bind ((← world).objects[·]?) | later "no object"
  let some c := E.program.classes.find? (·.key == o.cls) | later "no such class"
  let some f := (E.program.supers c).findSome? (·.func? m.name) | later "no such function"
  return f

/-- §2.2.3a §2.2.3a1 §2.2.3a2 §2.2.3a4 §2.2.3a6 §2.2.3a7 The value that a type has by itself, as a temporary. -/
def Env.default (E : Env) (loc : At) (t : Ty) : M (Option Value) :=
  let one (v : Value) : M (Option Value) := return some (← keep v)
  let new (items : Items) : M (Option Value) := return some (← keep (← fromWorld (·.newBox items t)))
  match t with
  | .option _ => one none_
  | .variant => one (.variant .unit)
  | .builtin .bool => one (.bool false)
  | .builtin .int => one (.int 0)
  | .builtin .float => one (.float 0)
  | .builtin .string => one (.text .string "")
  | .builtin .stringName => one (.text .name "")
  | .builtin .nodePath => one (.text .path "")
  | .array _ | .builtin .bareArray => new (.array #[])
  | .dict _ _ | .builtin .bareDict => new (.dict #[])
  | .struct_ d _ => do
    let some s := E.program.struct? d | later "no such struct"
    if s.fields.any (·.init.isNone) then return none
    let made ← s.fields.mapM fun f => do
      let x ← handedOver (← E.enter (.init loc f none))
      return (x, ← last)
    let v ← keep (.product (made.map (·.1)))
    takeOver (made.map (·.2))
    return some v
  | .builtin b => if (packedNames.map (·.2)).contains b then new (.array #[]) else return none
  | _ => return none

/-- §3.5.2.2 A method of a container of the type `self`, on arguments of the types `types`. -/
def Env.callOn (E : Env) (loc : At) (box : Value) (self : Ty) (name : String) (types : List Ty) (args : List Value) : M Value :=
  let from_ (s t : Ty) (v : Value) : Value := convert s t (seenAs s v)
  match elementOf self, entryOf self with
  | some item, _ =>
    let items := match types.head? with
      | some (.array s) => some (from_ s item)
      | some (.builtin .bareArray) => none
      | _ => some fun v => v
    Call.array { loc, box, item, default := E.default loc item } name types items args
  | _, some (key, item) =>
    let entries := match types.head? with
      | some (.dict k v) => some (from_ k key, from_ v item)
      | _ => none
    Call.dict { loc, box, item, default := E.default loc item } key name types entries args
  | _, _ => later "not a container"

/-! ## Places -/

/-- §4.3.2.2a A slot whose expressions are evaluated and that is not read yet. An index is as the source
gave it: by §4.3.2.2c a negative one becomes a place when the slot is read. -/
inductive Root where
  | local (x : Local)
  | member (object : Nat) (key : String × String)
  | static (of : DeclId) (key : String × String)
  | prop (object : Nat) (name : String)
  | item (box : Value) (index : Int64)
  | entry (box : Value) (key : Value)

/-- §4.3.2.2a §4.3.2.2c A step inside of a value, evaluated. -/
inductive Inner where
  | field (place : Nat)
  | index (loc : At) (index : Int64)

/-- §4.3.2.2c §4.3.2.2d The value in the slot, and the slot with the place that was read, to which a compound
assignment writes. `raw`: only to go on into it, so that nothing is copied out (§4.4.4.2c). -/
def Env.fetch (E : Env) (loc : At) (t : Ty) (raw : Bool) : Root → M (Root × Value)
  | .local x => return (.local x, ← readLocal x)
  | .member n key => do
    let some v := (← world).slot n key | fault "SlotEmpty" loc
    return (.member n key, v)
  | .static of key => do
    E.setup loc of
    let some v := ((← world).statics.lookup key).join | fault "SlotEmpty" loc
    return (.static of key, v)
  | .prop n x => do
    let some v := ((← world).objects[n]?).bind (·.props.lookup x) | later "a property as the engine made it"
    onWorld (·.say (.prop n x none))
    -- §4.3.2.3b: what the engine gives is a copy.
    match (← world).box? v with
    | some b => return (.prop n x, ← fromWorld (·.newBox b.items b.ty))
    | none => return (.prop n x, v)
  | .item box i => do
    let some xs := (← world).array? box | later "not an array"
    let some j := World.place i xs.size | fault "IndexOutOfRange" loc
    let v := xs[j]?.getD .unit
    return (.item box (.ofNat j), ← if raw then pure (seenAs t v) else out loc box t v)
  | .entry box k => do
    let some es := (← world).dict? box | later "not a dictionary"
    let some (l, v) := ((← world).entry? es k).bind (es[·]?) | fault "KeyMissing" loc
    -- §4.3.2.2d: the key that was hit is held, and is the one that is written.
    return (.entry box (← keep l), ← if raw then pure (seenAs t v) else out loc box t v)

/-- §4.3.1.2b §4.1.2.1 §6.2.2d The new value is in the slot before the old one goes, at once. A number that a property of the engine
would cut off does not go there. -/
def Env.store (E : Env) (loc : At) (v : Value) : Root → M Unit
  | .local x => writeLocal x v
  | .member n key => do release (← fromWorld (·.setSlot n key v))
  | .static of key => do
    E.setup loc of
    release (← fromWorld (·.setStatic key v))
  | .prop n x => do
    if let .int i := v then
      if int32Properties.contains x && Ops.wrapInt32 i != i then fault "NarrowInt" loc
    let w ← world
    let v ← match w.box? v with
      | some b => fromWorld (·.newBox b.items b.ty)
      | none => pure v
    let old := (w.objects[n]?).bind (·.props.lookup x)
    let set (o : Object) : Object := { o with props := (x, v) :: o.props.filter (·.1 != x) }
    onWorld fun w =>
      let w := (w.hold v).say (.prop n x (some (w.shown .plain v)))
      { w with objects := w.objects.modify n set }
    release old.toList
  | .item box i => do
    let w ← world
    let some xs := w.array? box | later "not an array"
    let some j := World.place i xs.size | fault "IndexOutOfRange" loc
    if w.readOnly box then fault "ReadOnly" loc
    let v ← takenIn loc box v
    onWorld fun w => (w.hold v).setArray box (xs.set! j v)
    release xs[j]?.toList
  | .entry box k => do
    if (← world).readOnly box then fault "ReadOnly" loc
    let (k, v) ← takenInto loc box k v
    release (← fromWorld (·.put box k v))

/-- §4.3.2.2c §4.5.1a What lies in a value behind some steps. -/
def Inner.get : List Inner → Value → M Value
  | [], v => return v
  | .field i :: ss, v => match v.items[i]? with
    | some v => Inner.get ss v
    | none => later "no such field"
  -- §4.5.1a: the parts of a vector are not counted from the end.
  | .index loc i :: ss, .engine t parts => do
    if !intVectors.contains t then later "a vector of this type"
    let some x := if 0 ≤ i then parts[i.toInt.toNat]? else none | fault "IndexOutOfRange" loc
    Inner.get ss (.int x.toInt64)
  | .index loc i :: ss, v => do
    let some xs := (← world).array? v | later "not an array"
    let some j := World.place i xs.size | fault "IndexOutOfRange" loc
    Inner.get ss (xs[j]?.getD .unit)

/-- §4.3.2.2c The value with another one behind some steps. A step by an index goes into the copy that the engine
gave (§4.3.2.3b), which is changed itself. -/
def Inner.set (new : Value) : List Inner → Value → M Value
  | [], _ => return new
  | .field i :: ss, v => do
    let some old := v.items[i]? | later "no such field"
    let new ← Inner.set new ss old
    return .product (v.items.set i new)
  | .index loc i :: ss, .engine t parts => do
    if !intVectors.contains t then later "a vector of this type"
    let some x := if 0 ≤ i then parts[i.toInt.toNat]? else none | fault "IndexOutOfRange" loc
    let .int new ← Inner.set new ss (.int x.toInt64) | later "a part of a vector is an int"
    return .engine t (parts.set i.toInt.toNat (Ops.wrapInt32 new).toUInt64)   -- §4.4.1d
  | .index loc i :: ss, v => do
    let w ← world
    let some xs := w.array? v | later "not an array"
    let some j := World.place i xs.size | fault "IndexOutOfRange" loc
    let new := narrow ((w.box? v).bind (·.packed)) (← Inner.set new ss (xs[j]?.getD .unit))
    onWorld (·.setArray v (xs.set! j new))
    return v

/-- §2.1.2.1 The place of a field in its struct. -/
def Program.field (p : Program) (t : Ty) (name : NameId) : M Nat := do
  let .struct_ d _ := t | later "not a struct"
  let some i := (p.struct? d).bind (·.fields.findIdx? (·.head.name == name)) | later "no such field"
  return i

/-- §5.2.1a1 §5.1.1.1 §5.1.2.2b2 §5.1.2.2c §5.1.2.2d3 A new object of the class `c`, for `C.new(...)` at `loc` or for the host. It is held from its
allocation to the end of the statement. -/
def Env.create (E : Env) (loc : At) (c : Class) (args : List Value) (config : List (NameId × Value)) : M Value := do
  let _ ← E.enter (.setup loc c)                                   -- §5.2.1a1
  let supers := E.program.supers c
  let slots := supers.reverse.flatMap fun d => d.vars.map fun v => (d, v)
  let key (d : Class) (v : Var) := (d.key, E.program.text v.head.name)
  let counted := E.program.counted (.script c.id)
  let object ← keep (← fromWorld (·.newObject c.key counted (slots.map fun (d, v) => (key d v, none))))
  let allocated ← last
  let some n := World.object? object | later "no object"
  -- §5.1.1.1: from the base on, in the order of the source.
  for (d, v) in slots do
    if v.start == .first then
      let first ← match v.init with
        | some _ => pure (some (← handedOver (← E.enter (.init loc v (some object)))))
        | none => E.default loc v.ty
      if let some x := first then
        let place ← last
        release (← fromWorld (·.setSlot n (key d v) x))
        takeOver [place]
  -- §5.1.2.2b2: the nearest `_init`, once.
  if let some f := supers.findSome? fun d => d.funcs.find? (E.program.text ·.head.name == "_init") then
    let _ ← E.enter (.func loc f (some object) args)
  -- §5.1.2.2c: in the order written.
  for (x, v) in config do
    let some (d, f) := slots.find? fun (_, f) => f.head.name == x | later "no such member"
    release (← fromWorld (·.setSlot n (key d f) v))
  -- §5.1.2.2d3
  let w ← world
  if slots.any fun (d, v) => v.start == .first && (w.slot n (key d v)).isNone then fault "RequiredMissing" loc
  -- The hold from the allocation is that of the expression, which gives its value last.
  let value ← keep object
  takeOver [allocated]
  return value

mutual

/-- §4.1.1.1 §4.1.1.1c §4.1.1.1d §4.1.1.2a §4.3.1.1b §4.3.2.3b §4.3.2.3c §5.1.2.1 §5.1.2.2a §5.2.1a3 §3.6.3.3a §3.6.3.3b §3.2.4h The value,
which is the last temporary now. `raw`: it is a container to go into. One that is read
out of another one is not copied for that, so a write into a packed array that is frozen is
refused and not lost (§4.4.4.2c). -/
def Expr.eval (E : Env) (raw : Bool := false) : Expr → M Value
  | .lit _ l t => keep (literal l t)
  | .here _ | .self _ _ => do keep (← self)
  | .read s t => do keep (← E.fetch s.loc t raw (← s.locate E)).2
  | .const loc by_ m t => do
    by_.eval E                                                      -- §4.1.1.1c
    let some c := E.program.class? m.of | later "no such class"
    let some v := c.consts.find? (·.head.name == m.name) | later "no such constant"
    let x ← E.enter (.const c v)
    -- §3.6.3.3a, §3.6.3.3b: only a value with an identity needs the class.
    if x.tokens.any fun | .text .. => false | .variant (.text ..) => false | _ => true then E.setup loc m.of
    keep (← fromWorld (·.handOut (seenAs t x)))
  | .field _ e name _ => do
    let v ← e.eval E
    let some x := v.items[← E.program.field e.ty name]? | later "no such field"
    keep (← if raw then pure x else fromWorld (·.handOut x))
  | .array _ items t => do
    let made ← Into.evalAll E items
    let packed := match t with | .builtin .bareArray => none | .builtin b => some b | _ => none
    let v ← keep (← fromWorld (·.newBox (.array (made.map fun (v, _) => narrow packed (bare v)).toArray) t))
    takeOver (made.map (·.2))
    return v
  | .dict _ entries t => do
    let made ← Entry.evalAll E entries
    let v ← keep (← fromWorld (·.newBox (.dict #[]) t))
    -- §4.1.1.1d: all are evaluated before the first is written.
    for ((k, _), (x, _)) in made do
      release (← fromWorld (·.put v (bare k) (bare x)))
    takeOver (made.flatMap fun ((_, i), (_, j)) => [i, j])
    return v
  | .unary _ op e _ => do keep (← operateOne op (← e.eval E))
  | .binary loc op l r _ => do
    let a ← l.eval E
    let b ← r.eval E
    keep (← operate loc op l.to r.to a b)
  | .logic _ isOr l r => do                                          -- §4.1.1.2a
    let .bool a ← l.eval E | later "not a bool"
    if a == isOr then keep (.bool a) else r.eval E
  | .call loc f args _ => do
    let (g, self) ← f.eval E
    let vs ← Into.evalAll E args
    let g ← match f with
      | .static .. => E.setup loc f.func.of; pure g                   -- §5.2.1a3
      | _ => pure g
    handedOver (← E.enter (.func loc g self (vs.map (·.1))))
  | .await _ f args _ => do
    let vs ← Into.evalAll E args
    keep (← waitFor f (vs.map (·.1)))
  -- §3.2.4h: each item is compared as what it is. What a method makes of the answers is as for an array of `bool` in which
  -- `true` is looked for.
  | .method loc (.array _ items .void) link args _ => do
    let made ← Into.evalAll E items
    let vs ← Into.evalAll E args
    let (some s, x :: more) := ((Into.types args).head?, vs.map (·.1)) | later "nothing to look for"
    let w ← world
    let hits := ((Into.types items).zip made).map fun (t, v, _) => Value.bool (w.equal s t x v)
    let box ← keep (← fromWorld (·.newBox (.array hits.toArray) (.array (.builtin .bool))))
    E.callOn loc box (.array (.builtin .bool)) (E.program.text link.id) [.builtin .bool] (.bool true :: more)
  | .method loc e link args _ => do
    let box ← e.eval E
    let vs ← Into.evalAll E args
    E.callOn loc box e.ty (E.program.text link.id) (Into.types args) (vs.map (·.1))
  | .change loc p link args _ => do
    -- §4.3.2.3b: the object, the arguments, then the copy, the change and the way back.
    let .mk slot t [] := p | later "a change inside of a copy"
    let root ← slot.locate E
    let vs ← Into.evalAll E args
    let (root, copy) ← E.fetch slot.loc t true root
    let copy ← keep copy
    let v ← E.callOn loc copy t (E.program.text link.id) (Into.types args) (vs.map (·.1))
    E.store slot.loc copy root
    keep v
  | .new loc _ _ of args config _ => do
    -- §5.1.2.2a: the arguments first, in the order written.
    let vs ← Into.evalAll E args
    let xs ← Named.evalAll E config
    match of with
    | .engine n => keep (← fromWorld (·.newObject (E.program.text n) (E.program.counted of) []))
    | .script d => do
      let some c := E.program.class? d | later "no such class"
      E.create loc c (vs.map (·.1)) (xs.map fun (x, v, _) => (x, v))
  | .make loc _ d fields _ => do
    -- §5.1.2.1: those given in the order written, then the others in the order of the struct.
    let some s := E.program.struct? d | later "no such struct"
    let given ← Named.evalAll E fields
    let others ← (s.fields.filter fun f => (given.lookup f.head.name).isNone).mapM fun f => do
      let x ← handedOver (← E.enter (.init loc f none))
      return (f.head.name, x, ← last)
    let all := given ++ others
    let v ← keep (.product (s.fields.filterMap fun f => (all.lookup f.head.name).map (·.1)))
    takeOver (all.map (·.2.2))
    return v
  | .print _ _ args => do
    let vs ← Expr.evalAll E args
    onWorld fun w => w.say (.line (String.join (vs.map fun (t, v) => w.shown (E.program.shape t) v)))
    keep .unit
  | .text _ _ isLen args => do
    let vs ← Expr.evalAll E args
    let w ← world
    if !isLen then keep (.text .string (String.join (vs.map fun (t, v) => w.shown (E.program.shape t) v)))
    else match vs with
      | [(_, .text _ s)] => keep (.int (.ofNat s.length))
      | [(_, v)] => match w.array? v, w.dict? v with
        | some xs, _ => keep (.int (.ofNat xs.size))
        | _, some es => keep (.int (.ofNat es.size))
        | _, _ => later "len"
      | _ => later "len"
  | .packed _ _ items _ => items.eval E

/-- §3.1.1 -/
def Into.eval (E : Env) : Into → M Value
  | .mk e _ t => return convert e.ty t (← e.eval E)

/-- §4.1.1.1b Each value with the place of its temporary. -/
def Into.evalAll (E : Env) : List Into → M (List (Value × Nat))
  | [] => return []
  | e :: es => do
    let v ← e.eval E
    let i ← last
    return (v, i) :: (← Into.evalAll E es)

/-- §4.1.1.1b -/
def Expr.evalAll (E : Env) : List Expr → M (List (Ty × Value))
  | [] => return []
  | e :: es => return (e.ty, ← e.eval E) :: (← Expr.evalAll E es)

/-- §4.1.1.1b §1.4.2e -/
def Named.evalAll (E : Env) : List Named → M (List (NameId × Value × Nat))
  | [] => return []
  | .mk _ x e :: es => do
    let v ← e.eval E
    let i ← last
    return (x, v, i) :: (← Named.evalAll E es)

/-- §4.1.1.1d §1.4.2b The key, then the value, with the places of their temporaries. -/
def Entry.evalAll (E : Env) : List Entry → M (List ((Value × Nat) × (Value × Nat)))
  | [] => return []
  | .pair _ k v :: es => do
    let k := (← k.eval E, ← last)
    let v := (← v.eval E, ← last)
    return (k, v) :: (← Entry.evalAll E es)
  | .named _ s _ to v :: es => do
    let k := (← keep (convert (.builtin .string) to (.text .string s)), ← last)
    let v := (← v.eval E, ← last)
    return (k, v) :: (← Entry.evalAll E es)

/-- §2.3.5d §4.1.1.1c What a member without an object is named through is evaluated once. -/
def Owner.eval (E : Env) : Owner → M Unit
  | .bare | .named _ => return
  | .through e => do let _ ← e.eval E

/-- §4.1.1.1b §2.6.3.2 §2.6.3.3b The function, and the object it runs on. -/
def Callee.eval (E : Env) : Callee → M (Func × Option Value)
  | .static _ by_ m => do
    by_.eval E
    return (← E.program.func m, none)
  | .method _ e m => do
    let object ← e.eval E
    return (← E.dispatch object m, some object)
  | .super _ _ m => return (← E.program.func m, some (← self))

/-- §4.3.2.2a §4.3.2.2b From the outside in. A container is read here, before the index is evaluated, and its
element is not. -/
def Slot.locate (E : Env) : Slot → M Root
  | .local _ x _ => return .local x
  | .member _ e m => do
    let some n := World.object? (← e.eval E) | later "no object"
    return .member n (E.program.key m)
  | .static _ by_ m => do
    by_.eval E
    return .static m.of (E.program.key m)
  | .prop _ e x => do
    let some n := World.object? (← e.eval E) | later "no object"
    return .prop n (E.program.text x)
  | .item _ e i => do
    let box ← e.eval E true
    let .int i ← i.eval E | later "an index is an int"
    return .item box i
  | .entry _ e k => do
    let box ← e.eval E true
    return .entry box (← k.eval E)
  | .key _ e x _ to => do
    let box ← e.eval E true
    return .entry box (← keep (convert (.builtin .string) to (.text .string (E.program.text x))))

end

/-- §4.3.2.2a §4.3.2.2c -/
def Step.eval (E : Env) (before : Ty) : List Step → M (List Inner)
  | [] => return []
  | .field _ name t :: ss => return .field (← E.program.field before name) :: (← Step.eval E t ss)
  | .index loc i t :: ss => do
    let .int i ← i.eval E | later "an index is an int"
    return .index loc i :: (← Step.eval E t ss)

/-- §4.3.2.1 §4.3.2.2 §4.3.1.1b A statement gives a value where it is a `return`. -/
def Stmt.run (E : Env) (s : Stmt) : M (Option Value) :=
  statement <| match s with
  | .var loc x _ _ t init => do
    match init with
    | some e => declare x (some (← e.eval E))
    | none => declare x (← E.default loc t)
    return none
  | .assign _ (.mk slot t steps) e => do
    let v ← e.eval E                              -- §4.3.2.1
    let root ← slot.locate E                      -- §4.3.2.2a
    let inner ← Step.eval E t steps
    if inner.isEmpty then
      E.store slot.loc v root                     -- §4.3.2.2d: the old value is not read
    else
      let (root, old) ← E.fetch slot.loc t true root  -- §4.3.2.2c
      E.store slot.loc (← Inner.set v inner (← keep old)) root
    return none
  | .update loc op (.mk slot t steps) _ left e result _ => do
    let r ← e.eval E                              -- §4.3.2.1
    let root ← slot.locate E                      -- §4.3.2.2a, §4.3.2.2b
    let inner ← Step.eval E t steps
    let (root, whole) ← E.fetch slot.loc t (!inner.isEmpty) root  -- §4.3.2.2d: the place is settled here
    let whole ← keep whole                        -- §4.3.1.1a
    let s := (Place.mk slot t steps).ty
    let old ← Inner.get inner whole
    let new ← keep (← operate loc op left e.to (convert s left old) r)
    E.store slot.loc (← Inner.set (convert result s new) inner whole) root
    return none
  | .expr _ e => do
    let _ ← e.eval E
    return none
  | .ret _ (some e) => do
    let v ← e.eval E
    onWorld (·.hold v)                            -- §4.3.1.2d
    return some v
  | .ret _ none => return some .unit
  | .loop _ cond body => E.enter (.round cond body)
  | .pass _ => return none

/-- §4.3.1.2d -/
def runAll (E : Env) : List Stmt → M (Option Value)
  | [] => return none
  | s :: rest => do
    match ← s.run E with
    | some v => return some v
    | none => runAll E rest

/-- §5.2 §5.2.2.1a §5.2.2.1b §5.2.2.1d1 §5.1.1 The bases first, then the variables in their order, then `_static_init`. -/
def Env.setUp (E : Env) (loc : At) (c : Class) : M Unit := do
  if let .script b := c.base then E.setup loc b
  let key (v : Var) := (c.key, E.program.text v.head.name)
  for v in c.statics do
    if v.start == .first then
      let first ← match v.init with
        | some _ => pure (some (← handedOver (← E.enter (.init loc v none))))
        | none => E.default loc v.ty
      if let some x := first then
        let place ← last
        release (← fromWorld (·.setStatic (key v) x))
        takeOver [place]
  if let some f := c.funcs.find? (E.program.text ·.head.name == "_static_init") then
    let _ ← E.enter (.func loc f none [])
  let w ← world
  if c.statics.any fun v => v.start == .first && (w.statics.lookup (key v)).join.isNone then
    fault "RequiredMissing" loc

/-- §4.1.3.2a §4.1.3.2b §4.3.1.1c §5.2.2.1a §5.2.2.1d1 §5.2.2.2 -/
def Env.body (E : Env) : (what : Enter) → M what.Gives
  | .func loc f self args => layer loc (.code f.piece (some .func)) self args (return (← runAll E f.body).getD .unit)
  | .init loc v self => match v.init with
    | some (_, e) => layer loc (.code v.piece (some .init)) self [] <| statement do
        let x ← e.eval E
        onWorld (·.hold x)
        return x
    | none => later "no first value"
  | .setup loc c => do
    let set (s : Setup) (w : World) : World := { w with setups := (c.key, s) :: w.setups.filter (·.1 != c.key) }
    match (← world).setups.lookup c.key with
    | some .ready | some .running => return .unit                   -- §5.2.2.2
    | some .failed => fault "StaticFailed" loc                      -- §5.2.2.1d1
    | _ =>
      onWorld (set .running)
      whether (E.setUp loc c) (set .ready) (set .failed)
      return .unit
  | .const c v => do
    let key := (c.key, E.program.text v.head.name)
    if let some x := (← world).consts.lookup key then return x
    let some (_, e) := v.init | later "a constant without a value"
    let made ← atLoad <| statement do
      let x ← e.eval E
      onWorld (·.hold x)
      return x
    let x ← fromWorld (·.freeze made)
    onWorld fun w => { w.hold x with consts := (key, x) :: w.consts }
    release [made]
    return x
  | .round cond body => do
    let .bool go ← statement (cond.eval E) | later "not a bool"
    if !go then return none
    match ← block (runAll E body) with
    | some v => return some v
    | none => E.enter (.round cond body)
  | .emptied items => releaseItems items
  | .ended n => do
    let some o := (← world).objects[n]? | later "no object"
    onWorld fun w => { w with objects := w.objects.modify n ({ · with alive := false }) }.say (.gone n)
    release (o.slots.reverse.filterMap (·.2))

/-! ## Steps -/

/-- §4.1.3.2b A run in which `into` has gone into every body. -/
def Run.within {α : Type} (into : (what : Enter) → State → Run (Except Out what.Gives × State)) : Run α → Run α
  | .done x => .done x
  | .asks q w go => .asks q w fun a w => (go a w).within into
  | .enters e s go => .passes s.world ((into e s).bind fun r => (go r).within into)
  | .passes w r => .passes w (r.within into)
  | .cut => .cut

/-- §4.1.3.2b §4.3.1.1c A body in `n` steps. Each body that is entered takes one, and so does each round of a loop, which is
entered from the round before it: `n` bounds how many are within one another. -/
def Program.enter (p : Program) : Nat → (what : Enter) → State → Run (Except Out what.Gives × State)
  | 0, _, _ => .cut
  | n + 1, what, s => (((Env.mk p).body what).run.run s).within (p.enter n)

/-- §4.1.3.2b -/
def Program.act {α : Type} (p : Program) (n : Nat) (x : M α) (s : State) : Run (Except Out α × State) :=
  (x.run.run s).within (p.enter n)

/-- §4.1.3.1 §4.3.1.4 The end of a run with a quiet host: it changes nothing, and lets the last entry of a dictionary go first, as
Godot 4.8 does (6b1d992 core/templates/hash_map.h:250). -/
def Run.end_ {α : Type} (s : State) : Run (Except Out α × State) → Except Out α × State
  | .done r => r
  | .passes _ r => r.end_ s
  | .asks (.next left) w go => (go (.nth (left - 1)) w).end_ s
  | .asks (.wait ..) .. => (.error (.later "it waits"), s)
  | .enters .. | .cut => (.error (.later "bodies"), s)

/-- §4.1.3.1 An action by itself, with a quiet host. The steps are more than §4.1.3.2a allows, by the classes that are set up on
the way, which count no layer, and by what is in one another as it goes. -/
def Program.alone {α : Type} (p : Program) (x : M α) (w : World) (place : At → CoreK.Loc := fun _ => .none) (steps : Nat := 4096) :
    Except Out α × State :=
  let s : State := { world := w, frame := { place } }
  (p.act steps x s).end_ s

/-- §4.3.1.4 What `Meaning.Act` does as these values are let go, with a quiet host. No code of a program runs by it. Each thing ends
once, so there are steps enough. -/
def World.letAllGo (w : World) (vs : List Value) : World :=
  (Program.alone { files := [], names := [] } (release vs) w (steps := w.boxes.size + w.objects.size + 1)).2.world

/-- §4.3.1.4 -/
def World.letGo (w : World) (v : Value) : World := w.letAllGo [v]

/-- §5.1.2.2 §6.3.2.1 What the host does, as the cases of tests/cases write it. -/
inductive HostStep where
  /-- §5.1.2.2 An object of the program's own class, without arguments. -/
  | new
  /-- §6.3.2.1 -/
  | call (name : String) (args : List Value)
  deriving Repr

/-- §4.1.3.1d A step of the host as an action. What it gives comes with one hold, which the host takes over. `root` is the
object that the host has made and holds. -/
def Program.takes (p : Program) (root : Option Value) (step : HostStep) : M Value := do
  let E : Env := { program := p }
  let some c := p.classes.head? | later "no class"
  match step with
  | .new => statement do
    let object ← E.create (.node 0) c [] []
    onWorld (·.hold object)
    return object
  | .call name args => do
    let some (d, f) := (p.supers c).findSome? fun d => (d.funcs.find? (p.text ·.head.name == name)).map (d, ·)
      | later s!"no function {name}"
    if f.static then E.setup (.node 0) d.id
    E.enter (.func (.node 0) f (if f.static then none else root) args)

/-- §4.1.3.1d A step of the host, an entry of its own, whose error ends there. -/
def Program.step (p : Program) (w : World) (root : Option Value) (step : HostStep) : Except Out (World × Option Value) :=
  match p.alone (p.takes root step) w with
  | (.error (.later what), _) => .error (.later what)
  | (.error _, s) => .ok (s.world, root)
  | (.ok v, s) => .ok (match step with
    | .new => (s.world, some v)
    | .call .. => (s.world.letGo v, root))

/-- §5.2.2 One world, through all the steps. -/
def Program.run (p : Program) (w : World) (root : Option Value) : List HostStep → Except Out World
  | [] => .ok w
  | step :: steps => do
    let (w, root) ← p.step w root step
    p.run w root steps

/-- §5.2.2 -/
def Program.start (p : Program) : World := { structs := p.shapes }

end Meaning
