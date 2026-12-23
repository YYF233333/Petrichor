/-
What a tree does (docs/spec chapters 4 and 5): a function from a world to a world.

- Every value that an expression gives is held until its statement ends (`keep`), and every
  place that takes a value holds it as well. An object dies when its last holder lets go,
  and nothing here says so again.
- A program error is logged where it happens and then leaves every statement and function on
  its way, each of which lets go of what it holds.
- `Env.enter` runs a body. The evaluation of a body goes down the tree, and `enter` counts
  down the bodies within one another, so nothing here needs a measure.

This is the form with some of its cases: the others end a run with `Out.later`, which no
comparison takes for a result.
-/
import Meaning.Tree
import Meaning.World
import Ops.Prims

namespace Meaning
open CoreK (Value)
open Types (Ty)

/-- §4.1.3.1 How a body ends without a result. -/
inductive Out where
  /-- §4.1.3.1c Logged already. No code can catch it. -/
  | fault
  /-- §4.1.3.1 Not of the language: the case is not stated yet, or the tree is not legal. -/
  | later (what : String)
  deriving DecidableEq, Repr, Inhabited

/-- §4.3.1.1b §4.3.1.2a What a running body has. -/
structure Frame where
  /-- §4.1.3.1a -/
  place : At → CoreK.Loc
  self : Option Value := none
  /-- §4.3.1.2a The variables and parameters, the last one that was reached first. -/
  locals : List (Local × Option Value) := []
  /-- §4.3.1.1b What the statement has made so far, the last one first. -/
  temps : List Value := []

/-- §4.1.3.2a -/
structure State where
  world : World
  frame : Frame
  /-- How many layers are active. -/
  depth : Nat := 0

/-- §4.1.2.1 The state outlives a failure: what was done before it stays done. -/
abbrev M := ExceptT Out (StateM State)

/-- §4.1.3.1 -/
def later {α : Type} (what : String) : M α := throw (.later what)

/-- §4.1.2.1 -/
def onWorld (f : World → World) : M Unit := modify fun s => { s with world := f s.world }

/-- §4.1.3.1a §4.1.3.1b Reports a program error, before anything is released. -/
def fault {α : Type} (kind : String) (loc : At) : M α := do
  onWorld (World.say (.fault kind ((← get).frame.place loc)))
  throw .fault

/-- §4.3.1.1a §4.3.1.1b -/
def keep (v : Value) : M Value := do
  modify fun s => { s with world := s.world.hold v, frame := { s.frame with temps := v :: s.frame.temps } }
  return v

/-- §4.3.1.1b §4.3.1.2d `x`, and `after` whichever way it ends. -/
def finally_ {α : Type} (x : M α) (after : State → State) : M α :=
  ExceptT.mk do
    let r ← x.run
    modify after
    return r

/-- §4.3.1.1b One simple statement: at its end, what it has made goes, the last first. -/
def statement {α : Type} (x : M α) : M α :=
  finally_ x fun s => { s with world := s.frame.temps.foldl World.letGo s.world, frame := { s.frame with temps := [] } }

/-! ## Values -/

/-- §3.1.1.2a §3.1.1.2c §3.1.1.5 -/
def widen : Ty → Ty → Value → Value
  | .builtin .int, .builtin .float, .int n => .float (Ops.floatOfInt n).toBits
  | _, .builtin .string, .text _ s => .text .string s
  | _, .builtin .stringName, .text _ s => .text .name s
  | _, .builtin .nodePath, .text _ s => .text .path s
  | .variant, .variant, v => v
  | _, .variant, v => .variant v
  | _, _, v => v

/-- §3.1.1.3a `f` on what lies inside `n` layers, if they are all there. -/
def inside (f : Value → Value) : Nat → Value → Value
  | 0, v => f v
  | n + 1, .arm "Some" (.pair v .unit) => .arm "Some" (.pair (inside f n v) .unit)
  | _, v => v

/-- §3.1.1.3a -/
def some_ (v : Value) : Value := .arm "Some" (.pair v .unit)

/-- §3.1.1 `s ⇒ t` on a value, where it is legal. The types alone say what happens. -/
def convert (s t : Ty) (v : Value) : Value :=
  let v := inside (widen s.peel.2 t.peel.2) s.peel.1 v
  (List.range (t.peel.1 - s.peel.1)).foldl (fun v _ => some_ v) v

/-- §1.3.2a §1.3.2b §1.3.2c §1.3.2d §1.3.2e -/
def literal (l : Syntax.Literal) (t : Ty) : M Value :=
  match l with
  | .int n => return .int n
  | .twoTo63 => return .int Int64.minValue
  | .float bits => return .float bits
  | .string s => return .text .string s
  | .stringName s => return .text .name s
  | .nodePath s => return .text .path s
  | .bool b => return .bool b
  | .null | .none => return if t = .variant then .variant .unit else .arm "None" .unit

/-- §3.5.1a §4.4.1a An operator on operands of the types of its row. -/
def operate (loc : At) (op : SyntaxKinds.BinaryOp) (a b : Value) : M Value :=
  match op, a, b with
  | .add, .int m, .int n => return .int (Ops.addInt m n)
  | .subtract, .int m, .int n => return .int (Ops.subInt m n)
  | .multiply, .int m, .int n => return .int (Ops.mulInt m n)
  | .divide, .int m, .int n => if n == 0 then fault "IntDivByZero" loc else return .int (Ops.divInt m n)
  | .modulo, .int m, .int n => if n == 0 then fault "IntDivByZero" loc else return .int (Ops.modInt m n)
  | .add, .text _ s, .text _ t => return .text .string (s ++ t)
  | _, _, _ => later "operator"

/-- §3.5.1a §3.5.1c §3.5.1d -/
def operateOne (op : SyntaxKinds.UnaryOp) (v : Value) : M Value :=
  match op, v with
  | .plus, v => return v
  | .negate, .int n => return .int (Ops.negInt n)
  | .negate, .float bits => return .float (-Float.ofBits bits).toBits
  | .bitNot, .int n => return .int (Ops.bitNot n)
  | .not, .bool b => return .bool !b
  | _, _ => later "operator"

/-! ## Places -/

/-- §4.3.2.2a A slot whose expressions are evaluated and that is not read yet. An index is as
the source gave it: by §4.3.2.2c a negative one becomes a place when the slot is read. -/
inductive Root where
  | local (x : Local)
  | item (box : Value) (index : Int64)

/-- §4.3.2.2c §4.3.2.2d The value in the slot, and the slot with the place that was read, to which a
compound assignment writes. -/
def Root.fetch (loc : At) : Root → M (Root × Value)
  | .local x => do
    match ((← get).frame.locals.lookup x).join with
    | some v => return (.local x, v)
    | none => later "§3.7.1.1 refuses a variable without a value"
  | .item box i => do
    let some xs := (← get).world.array? box | later "not an array"
    match World.place i xs.size with
    | some j => return (.item box (.ofNat j), xs[j]!)
    | none => fault "IndexOutOfRange" loc

/-- §4.3.1.2b §4.1.2.1 The new value is in the slot before the old one goes. -/
def Root.store (loc : At) (v : Value) : Root → M Unit
  | .local x => do
    let old := ((← get).frame.locals.lookup x).join
    onWorld (·.hold v)
    modify fun s =>
      { s with frame := { s.frame with locals := s.frame.locals.map fun l => if l.1 == x then (x, some v) else l } }
    if let some old := old then onWorld (·.letGo old)
  | .item box i => do
    let some xs := (← get).world.array? box | later "not an array"
    match World.place i xs.size with
    | none => fault "IndexOutOfRange" loc
    | some j =>
      if (← get).world.readOnly box then fault "ReadOnly" loc
      onWorld fun w => ((w.hold v).setArray box (xs.set! j v)).letGo xs[j]!

/-! ## Bodies -/

/-- §4.1.3.2b What a body can enter, with the place that a layer too many is an error of. -/
inductive Enter where
  /-- §4.1.3.2b1 -/
  | func (loc : At) (f : Func) (self : Option Value) (args : List Value)
  /-- §4.1.3.2b2 A first value, or the default of a field. -/
  | init (loc : At) (v : Var) (self : Option Value)
  /-- §5.2.2.1 -/
  | setup (loc : At) (c : Class)

/-- §4.1.1.1b -/
structure Env where
  program : Program
  /-- §4.3.1.2d The result comes with one hold, which the caller takes over. -/
  enter : Enter → M Value

/-- §2.3.4 -/
def Program.func (p : Program) (m : Member) : M Func :=
  match (p.classes.find? (·.id == m.of)).bind fun c => c.funcs.find? (·.head.name == m.name) with
  | some g => return g
  | none => later "no such function"

/-- §4.3.1.1b What `enter` gives is held already. -/
def handedOver (v : Value) : M Value := do
  modify fun s => { s with frame := { s.frame with temps := v :: s.frame.temps } }
  return v

mutual

/-- §4.1.1.1 §4.3.1.1b -/
def Expr.eval (E : Env) : Expr → M Value
  | .lit _ l t => do keep (← literal l t)
  | .read s _ => do
    let root ← s.locate E
    keep (← root.fetch s.loc).2
  | .array _ items _ => do
    let vs ← Into.evalAll E items
    let (w, v) := (← get).world.newBox (.array vs.toArray)
    onWorld fun _ => w
    keep v
  | .unary _ op e _ => do keep (← operateOne op (← e.eval E))
  | .binary loc op l r _ => do
    let a ← l.eval E
    let b ← r.eval E
    keep (← operate loc op a b)
  | .call loc (.static _ .bare f) args _ => do
    let vs ← Into.evalAll E args
    handedOver (← E.enter (.func loc (← E.program.func f) none vs))
  | .method loc of link args _ => do
    let box ← of.eval E
    let vs ← Into.evalAll E args
    match E.program.text link.id, vs, (← get).world.array? box with
    | "append", [v], some xs =>
      if (← get).world.readOnly box then fault "ReadOnly" loc
      onWorld fun w => (w.hold v).setArray box (xs.push v)
      return .unit
    | _, _, _ => later "method"
  | .new loc _ _ (.script id) args config _ => do
    -- §5.1.2.2a, §5.2.1a1, §5.1.2.2b2, §5.1.1.1: arguments, class, object, first values.
    let _ ← Into.evalAll E args
    let some c := E.program.classes.find? (·.id == id) | later "no such class"
    if !c.vars.isEmpty || !config.isEmpty || !c.funcs.isEmpty then later "§5.1.2.2"
    let _ ← E.enter (.setup loc c)
    let (w, v) := (← get).world.newObject c.key true
    onWorld fun _ => w
    keep v
  | .print _ _ args => do
    let vs ← Expr.evalAll E args
    onWorld fun w => w.say (.line (String.join (vs.map (w.text (w.boxes.size + 1) false))))
    return .unit
  | _ => later "expression"

/-- §3.1.1 -/
def Into.eval (E : Env) : Into → M Value
  | .mk e _ t => return convert e.ty t (← e.eval E)

/-- §4.1.1.1b -/
def Into.evalAll (E : Env) : List Into → M (List Value)
  | [] => return []
  | e :: es => return (← e.eval E) :: (← Into.evalAll E es)

/-- §4.1.1.1b -/
def Expr.evalAll (E : Env) : List Expr → M (List Value)
  | [] => return []
  | e :: es => return (← e.eval E) :: (← Expr.evalAll E es)

/-- §4.3.2.2a §4.3.2.2b From the outside in. The container is read here, before the index is
evaluated, and its element is not. -/
def Slot.locate (E : Env) : Slot → M Root
  | .local _ x _ => return .local x
  | .item _ of i => do
    let box ← of.eval E
    match ← i.eval E with
    | .int i => return .item box i
    | _ => later "an index is an int"
  | _ => later "slot"

end

/-- §4.3.2.1 §4.3.2.2 §4.3.1.1b A statement gives a value where it is a `return`. -/
def Stmt.run (E : Env) (s : Stmt) : M (Option Value) :=
  statement <| match s with
  | .var _ x _ _ _ (some e) => do
    let v ← e.eval E
    onWorld (·.hold v)
    modify fun s => { s with frame := { s.frame with locals := (x, some v) :: s.frame.locals } }
    return none
  | .assign _ (.mk root _ []) e => do
    let v ← e.eval E               -- §4.3.2.1
    let p ← root.locate E          -- §4.3.2.2a
    p.store root.loc v             -- §4.3.2.2d: the old value is not read
    return none
  | .update loc op (.mk root t []) _ left e result _ => do
    let r ← e.eval E               -- §4.3.2.1
    let p ← root.locate E          -- §4.3.2.2a, §4.3.2.2b
    let (p, old) ← p.fetch root.loc  -- §4.3.2.2d: the place is settled here
    let _ ← keep old               -- §4.3.1.1a
    let new ← operate loc op (convert t left old) r
    p.store root.loc (convert result t new)
    return none
  | .expr _ e => do
    let _ ← e.eval E
    return none
  | .ret _ (some e) => do
    let v ← e.eval E
    onWorld (·.hold v)             -- §4.3.1.2d
    return some v
  | .ret _ none => return some .unit
  | .pass _ => return none
  | _ => later "statement"

/-- §4.3.1.2d -/
def runAll (E : Env) : List Stmt → M Value
  | [] => return .unit
  | s :: rest => do
    match ← s.run E with
    | some v => return v
    | none => runAll E rest

/-- §4.1.3.2a §4.1.3.2b `n` bounds the bodies within one another. It is larger than what §4.1.3.2a
allows, by the classes that are set up on the way, which count no layer. -/
def enter (program : Program) : Nat → Enter → M Value
  | 0, _ => later "bodies"
  | n + 1, .func loc f self args => do
    let caller ← get
    if 1024 ≤ caller.depth then fault "CallDepth" loc
    let locals := (args.zipIdx.map fun (v, x) => (x, some v)).reverse
    set { world := args.foldl World.hold caller.world, depth := caller.depth + 1,
          frame := { place := .code f.piece (some .func), self, locals } : State }
    -- §4.3.1.2d: the variables in reverse, then the parameters from right to left.
    finally_ (runAll { program, enter := enter program n } f.body) fun s =>
      { caller with world := (s.frame.locals.filterMap (·.2)).foldl World.letGo s.world }
  | _ + 1, .setup _ c => if c.statics.isEmpty then return .unit else later "§5.2.2.1"
  | _ + 1, .init .. => later "§5.1.1.1"

/-- §5.1.2.2 §6.3.2.1 What the host does, as the cases of tests/cases write it. -/
inductive HostStep where
  /-- §5.1.2.2 -/
  | new
  /-- §6.3.2.1 -/
  | call (name : String) (args : List Value)

/-- §5.2.2 The runs of a file: one world, through all the steps. For now of a static function. -/
def Program.run (p : Program) (w : World) : List HostStep → Except Out World
  | [] => .ok w
  | .call name args :: steps => do
    let some g := p.classes.head?.bind (·.funcs.find? (p.text ·.head.name == name)) | .error (.later "no such function")
    let start : State := { world := w, frame := { place := fun _ => .none } }
    match (enter p 2048 (.func (.node 0) g none args)).run start with
    | (.error (.later what), _) => .error (.later what)
    | (.error .fault, s) => p.run s.world steps
    | (.ok v, s) => p.run (s.world.letGo v) steps
  | .new :: _ => .error (.later "§5.1.2.2")

end Meaning
