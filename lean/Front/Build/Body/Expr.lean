import Front.Build.Body.Back
import Front.Check.Backing
import Front.Check.Required

/-
The code of an expression that has been checked.

The checker leaves in its state what each name stands for, what each call goes to and which type each place wants.
Here the tree is gone through once more, and each operation and conversion is asked for again from the judge that
the step of the checker asked, as `Front.Check.Constant` does for the value of a constant. So nothing is chosen by
another rule, and what a round of a loop has only tried is not there. The operators of one node share its slot, so
the type of the left operand comes from here and not from the state.

The state is the one behind the whole body. What was known only at a point of it, the step there has left at the node:
the type that a name is read as (`Key.read`), and what can come of a condition (`Key.outcome`).

What this has no code for is refused as `Issue.internal`, which says nothing against the source.
-/

namespace Front.Build.Selected
open Types Out Syntax Check

/-- The compiler cannot make code of what stands here yet. -/
def noCode {α : Type} (what : String) (at_ : Out.Place) : Judge St α := .refuse (.internal what) at_

/-- A value that is stored as it is written. -/
def isPlain : Ty → ConstVal → Bool
  | .builtin .int, .int _ | .builtin .float, .float _ | .builtin .bool, .bool _ | .builtin .string, .string _
  | .builtin .stringName, .stringName _ | .builtin .nodePath, .nodePath _ => true
  | _, _ => false

/-- What stands before the dot of a name. -/
inductive From where
  /-- Nothing, or `self`. -/
  | bare
  /-- The name of a type, at this node. -/
  | type (n : UInt32)
  /-- The value of this node. -/
  | value (n : UInt32)
  | super

/-- What stands before a link: its node, and how the source comes to that. -/
structure Before where
  node  : UInt32
  from_ : From := .bare

/-- The value before its own dot. -/
def Before.on (b : Before) : Option UInt32 :=
  match b.from_ with
  | .value n => some n
  | _ => none

def isCalled : List Link → Bool
  | .call .. :: _ => true
  | _ => false

def bool (b : Bool) : Exp := .const (.builtin .bool) (.bool b)

/-- `and`, or `or`, of these conditions. The next one is only evaluated if those before it leave it open. -/
def connected (and_ : Bool) : List Exp → Exp
  | [] => bool and_
  | [e] => e
  | e :: es => if and_ then .pick e (connected and_ es) (bool false) (.builtin .bool)
    else .pick e (bool true) (connected and_ es) (.builtin .bool)

/-- `e` behind the value `a`, which is evaluated though nobody wants it (§4.1.1 point 1). -/
def behind (a : Option Exp) (e : Exp) : Exp :=
  match a with
  | none | some (.const ..) | some (.var ..) | some (.self ..) => e
  | some a => .after a e

/-- `e` as a `t` that is above its type. -/
def seenAs (at_ : Out.Place) (t : Ty) (e : Exp) : Exp :=
  let x : Form [e.type] e.type := .arg 0
  if e.type = t then e else .op at_ { form := Builtin.asType t x } [e]

/-! ## `is` and `as` -/

/-- A `u` as a `t`, if it is one (§3.1.3). `sure`: each is. `ours`: its class is one of this language, so a reference to
it has a binding, and the object is looked at only while that holds. -/
def cast (sure ours : Bool) (u t : Ty) : Form [u] (.option t) :=
  let x : Form [u] u := .arg 0
  if sure then Builtin.of1 makeSome (Builtin.asType t x)
  else if h : u = .variant then Builtin.of1 (Library.variant_as t) (.arg 0 (by simp [h]))
  else if Builtin.Host.isObject u && !(t matches .packedScene _) then
    if ours then Builtin.of1 (Library.object_recast u t) x else Builtin.of1 (Library.object_as t) (Builtin.asObject u x)
  else Builtin.of1 (Library.variant_as t) (Builtin.of1 (Library.variant_of u) x)

/-- The same of what is inside of `k` layers of `Option`. -/
def castIn {u t : Ty} (f : Form [u] (.option t)) : (k : Nat) → Form [layers k u] (.option t)
  | 0 => f
  | k + 1 => .case (.arg 0) .option (.cons (.row makeNone .nil) (.cons (.on (.cons (.arg 1) .nil) (castIn f k)) .nil))

/-- `e as t`, a `t?`. -/
def castOf (at_ : Out.Place) (sure ours : Bool) (t : Ty) (e : Exp) : Option Exp :=
  let (k, u) := Operator.peel e.type
  if h : layers k u = e.type then some (.op at_ { form := (h ▸ castIn (cast sure ours u t) k : Form [e.type] (.option t)) } [e])
  else none

/-- `None`, as a `t?`. -/
def nothing (at_ : Out.Place) (t : Ty) : Exp := .op at_ { form := (.row makeNone .nil : Form [] (.option t)) } []

/-- `e`, a `t?`, is not `None`. -/
def isThere (at_ : Out.Place) (t : Ty) (there : Bool) (e : Exp) : Exp :=
  .op at_ { form := (.case (.arg 0) .option (.cons (.bool !there) (.cons (.bool there) .nil)) : Form [.option t] (.builtin .bool)) } [e]

/-! ## Where the code stands -/

/-- What `is` has found of the local `x`: a reference as a `type`, in the local `kept`, a `type?`. The object can get another
script meanwhile, and this one stays with the binding that the test saw (§4.2.2 point 2). So who reads `x` as a `type` takes it
from there, and does not look at the object again. -/
structure Found where
  x     : LocalId
  type  : Ty
  kept  : VarId
  /-- On every way to this point the last such test of `x` has held. -/
  holds : Bool := false

/-- What the code around has, beside what the checker keeps. -/
structure At extends Check.Cx where
  /-- Each local and type once, the last one declared first. -/
  found : List Found := []
  /-- The locals whose first value comes by an assignment. Each is kept as a `t?`, which is `None` before that. -/
  late  : List LocalId := []

instance : Coe At Check.Cx := ⟨At.toCx⟩

section
variable (c : At)

/-- The value of the local `x`, a `t`. If its first one comes later, the check has seen that it is there (§3.7.1 point 1). -/
def localValue (x : LocalId) (t : Ty) : Exp := if c.late.contains x then .shown t (.var x (.option t)) else .var x t

/-- The first look at the code has said something else. -/
def lost {α : Type} (n : UInt32) : Judge St α := .refuse (.internal "the code does not follow from the check") (c.at_ n)

def value (n : UInt32) (t : View) (e : Exp) : Judge St Worked := do
  let o : Types.Origin ← if asksOrigin t then (·.origin) <$> look (.trace n) else pure {}
  return ⟨.val n t o, .val e⟩

/-- `x`, which the node `n` gives, as its place takes it. -/
def taken (n : UInt32) (x : Worked) : Judge St Exp := do
  let e ← match x, ← look (.goal n) with
    | ⟨.val .., .val e⟩, none => pure e
    | ⟨s, p⟩, goal => do
      let ⟨_, b⟩ ← decide c.where_ s goal
      pure (built c.at_ b p)
  if (← look (.type n)).ty ≠ e.type then lost c n
  return e

/-- The same as an operand of something else. -/
def settled (n : UInt32) (x : Worked) : Judge St Worked := do
  let e ← taken c n x
  value n (← look (.type n)) e

def condition (x : Worked) : Judge St Exp := do return built c.at_ (← fit c.where_ x.1 (.builtin .bool)) x.2

/-- How the condition at `n` comes out, if the check has found that it does so only (§3.7.1 point 5). Where nothing
reaches it, it does not come out at all. -/
def known (n : UInt32) : Judge St (Option Bool) := do
  let (yes, no) ← look (.outcome n)
  return if yes == no then none else some yes

/-! ## What belongs to a class -/

/-- The declaration `d`, which `n` names, and the class or interface that it stands in. `args` are the type arguments
of that. -/
def memberOf {α : Type} (n : UInt32) (d : DeclId) (args : List α) : Judge St (Front.Decl × DeclId) := do
  let some e ← decl? d | lost c n
  let some k := e.parent | lost c n
  let some o ← decl? k | lost c n
  if !(o.kind matches .cls | .iface) then noCode "a member of a struct" (c.at_ n)
  if !args.isEmpty then noCode "a class with type parameters" (c.at_ n)
  return (e, k)

/-- The object that `b` is asked of, where `a` is the value before its dot. -/
def receiver (b : Before) (a : Option Exp) : Judge St Recv :=
  match b.from_, a with
  | .value _, some e => pure (.on e)
  | .bare, none | .super, none => if c.site.self then pure .self else lost c b.node
  | _, _ => lost c b.node

/-- `self` as an operand, at the place of the node `n`. -/
def ownObject (n : UInt32) : Worked := ⟨.val n c.view {}, .val (.self (c.at_ n) c.view.ty)⟩

/-- The property of the engine that a name stands for. -/
def hostProp : Thing → Option HostProp
  | .host (.cls (.engine k)) x (.prop read write get set index range) =>
    some { owner := k, name := x, read := read.ty, write := write.map TyN.ty, get, set, index, range }
  | _ => none

/-- Where an object has the variable or property `t`, which `n` names. -/
def slotOf (n : UInt32) (t : Thing) : Judge St Slot := do
  match t with
  | .decl d args => do
    let (e, k) ← memberOf c n d args
    if e.kind != .var then noCode "a signal" (c.at_ n)
    return if (← decl? k).any (·.kind == .iface) then .asked k d else .member k d
  | t =>
    let some p := hostProp t | lost c n
    return .prop p

/-- `b` names the storage of the variable `d` of the class `k`, behind the value `a`, and not what others see of `d` (§2.2
point 4). This is code of an accessor of it, and the name stands alone, behind `self`, or behind the name of `k` itself. -/
def isDirect (b : Before) (a : Option Exp) (k d : DeclId) : Judge St Bool := do
  let .body body := c.site.piece | return false
  let near ← match b.from_, a with
    | .bare, _ | .value _, some (.self ..) => pure true
    | .type n, _ => match ← look (.thing n) with
      | .type (.type (.cls (.script x) _)) | .type (.decl x _) => pure (x == k)
      | _ => pure false
    | _, _ => pure false
  if near then accessorFor body d else return false

/-- What holds the variable or property `t`, which `b` names behind the value `a`. A static one is not asked of `a`. -/
def cellOf (b : Before) (a : Option Exp) (t : Thing) : Judge St Cell := do
  if let .decl d args := t then
    let (e, k) ← memberOf c b.node d args
    let direct ← isDirect c b a k d
    if e.static then
      if e.kind != .var then noCode "a signal" (c.at_ b.node)
      return if direct then .backing k d else .static k d
    if direct then return .of (← receiver c b a) (.backing k d)
  return .of (← receiver c b a) (← slotOf c b.node t)

/-- `x`, whose type is that of the declaration, as what tests have shown of the name or member `n` (§3.7.1). What its place
makes of that comes later. -/
def viewed (n : UInt32) (x : Exp) : Judge St Worked := do
  let read ← look (.read n)
  let t := read.ty
  if t = x.type then value n read x
  else if layers (x.type.peel.1 - t.peel.1) t = x.type then value n read (.shown t x)
  else
    let kept : Option Found := match x with
      | .var x _ | .shown _ (.var x _) => c.found.find? fun f => f.x == x && f.type == t && f.holds
      | _ => none
    match kept with
    | some f => value n read (.shown t (.var f.kept (.option t)))
    -- Two tests can agree on what neither of them has asked.
    | none => noCode "what `is` shows here of the class of a variable" (c.at_ n)

/-- The value of the name or member `b`; none if it stands for a type or a function. `a` is the value before its dot. -/
def named (b : Before) (a : Option Exp) : Judge St (Option Worked) := do
  let n := b.node
  let at_ := c.at_ n
  let t ← look (.thing n)
  let some f ← Read.valueOf c n t b.on | return none
  let type := f.type.ty
  let e : Exp ← match f.source with
    | .local_ x => pure (localValue c x type)
    | .constant v => if isPlain type v then pure (behind a (.const type v)) else noCode "a constant of this type" at_
    | .free g => pure (behind a (.op at_ { form := g } []))
    | .of g => match a with
      | some a => pure (.op at_ { form := g } [a])
      | none => lost c n
    | .runtime => match t with
      | .decl .. => do
        let x ← cellOf c b a t
        pure (if x matches .static .. then behind a (.read at_ x type) else .read at_ x type)
      | .autoload x _ => pure (.read at_ (.autoload x) type)
      | .singleton (.engine k) => pure (.read at_ (.singleton k) type)
      | _ => noCode "a signal of the engine" at_
    | .property => do
      let x ← cellOf c b a t
      match x with
      | .of on (.prop p) =>
        -- What `@owner` promises is looked at (§6.6.2 point 3).
        if p.owner = Front.Word.Node && (← .fact (.text p.name)) == "owner" then
          let ⟨r, g⟩ := Builtin.owner (match type with | .option _ => none | t => some t)
          if r ≠ type then lost c n
          let node := match on with | .self => .self at_ c.view.ty | .on e => e
          pure (.op at_ { form := g } [seenAs at_ Builtin.nodeTy node])
        else pure (.read at_ x type)
      | _ => pure (.read at_ x type)
    | .field .. => noCode "a field of a struct" at_
    | .case => noCode "a case of an enum" at_
  some <$> viewed c n e

/-- An operation that has been chosen, on these operands. -/
def applied (n : UInt32) (at_ : Out.Place) {ss : List Check.Shape} {t : View} (r : Operator.Ready ss t) (ps : PartsAll ss) :
    Judge St Worked := value n t (.op at_ { form := r.op.form } (builds c.at_ r.how ps))

/-- An operator that has been chosen, and its operands. -/
def operation : {ss : List Check.Shape} → {t : View} → Operator.Use ss t → PartsAll ss → Op × List Exp
  | _, _, .whole r, ps => ({ form := r.op.form }, builds c.at_ r.how ps)
  | _, _, .items _, .cons _ (.cons p _) => nomatch p

def literal (n : UInt32) (v : Syntax.Literal) : Judge St Worked := do
  match v with
  | .int x => value n (.builtin .int) (.const (.builtin .int) (.int x))
  | .float x => value n (.builtin .float) (.const (.builtin .float) (.float x))
  | .bool x => value n (.builtin .bool) (bool x)
  | .stringName x => value n (.builtin .stringName) (.const (.builtin .stringName) (.stringName x))
  | .nodePath x => value n (.builtin .nodePath) (.const (.builtin .nodePath) (.nodePath x))
  | .string x =>
    let v : Builtin × ConstVal := match (← look (.goal n)).bind Check.Literal.asWanted with
      | some .stringName => (.stringName, .stringName x)
      | some .nodePath => (.nodePath, .nodePath x)
      | _ => (.string, .string x)
    value n (.builtin v.1) (.const (.builtin v.1) v.2)
  | .none | .null => return ⟨.none n, .none⟩
  | .twoTo63 => lost c n

/-- `x == None` at `n`, or with `equal` not set `x != None`. -/
def isNone (n : UInt32) (equal : Bool) (x : Exp) : Judge St Worked := do
  let some f := Operator.isNone x.type | lost c n
  value n (.builtin .bool) (.op ⟨c.site.piece, .operator n 0⟩ { form := if equal then f else Builtin.negated f } [x])

/-- `$Path` and `%Unique` at `n`, which are `self.get_node(path)`. -/
def node (n : UInt32) (path : Option String) : Judge St Worked := do
  let some path := path | lost c n
  let t ← look (.type n)
  let at_ := c.at_ n
  let self := seenAs at_ Builtin.nodeTy (.self at_ c.view.ty)
  if Engine.goes path = .parent && t.ty ≠ Builtin.nodeTy then value n t (.op at_ { form := Builtin.parentAs t.ty } [self])
  else
    let get : Form [Builtin.nodeTy, .builtin .nodePath] t.ty := Builtin.of2 (Library.node_get t.ty) (.arg 0) (.arg 1)
    value n t (.op at_ { form := get } [self, .const (.builtin .nodePath) (.nodePath path)])

/-- Whether each value of the type `is` is a `t`, and whether a reference inside of it has a binding (`cast`). `at_` is where
`t` is written. -/
def tested (at_ : UInt32) (is t : Ty) : Judge St (Bool × Bool) := do
  let (_, u) := Operator.peel is
  let some p ← Test.probe c at_ u t | lost c at_
  let ours ← match u with
    | .cls (.script d) _ => (·.isSome) <$> decl? d
    | .iface .. => pure true
    | _ => pure false
  return (p matches .sure, ours)

/-! ## Calls -/

/-- An argument of a call, with its name and the node of that if it has one. -/
structure Passed where
  name  : Option (NameId × UInt32) := none
  value : Worked

/-- `x = e` among the arguments of `C.new(...)`, for a new object of the type `t`. -/
def given (t : View) (x : NameId) (n : UInt32) (e : Exp) : Judge St Given := do
  return .mk ⟨c.site.piece, .name n⟩ (← slotOf c n (← member c.site n t x)) e

/-- `C.new(args)` at `n`, which goes to `k`. -/
def created (n : UInt32) (k : Callee) (x : Created) (args : List Passed) : Judge St Worked := do
  if !x.args.isEmpty then noCode "a class with type parameters" (c.at_ n)
  let mut es := []
  let mut sets := []
  for a in args do
    let some e := a.value.exp? | lost c n
    match a.name with
    | none => es := es ++ [e]
    | some (y, m) => sets := sets ++ [← given c k.result y m e]
  -- An error in the source, which no step of the check can see (`Check.filled_5_1_2_2`).
  if let .script d := x.cls then
    filled_5_1_2_2 (c.at_ n) d (sets.filterMap fun | .mk _ (.member _ d) _ => some d | _ => none)
  value n k.result (.new (c.at_ n) x.cls es sets k.result.ty)

/-- The method that `b` names changes what it is called on, the value of the node `m`. -/
def changesIn (b : Before) (m : UInt32) : Judge St Bool := do
  match ← look (.thing b.node) with
  | .host _ x _ | .language x => Place.changes (← look (.type m)) x
  | _ => return false

/-- `w`, the call at `n` of a method that changes its first operand in place. If a property gives a copy for that, the property
gets it back (§4.3.2 point 3). -/
def writtenBack (n : UInt32) (w : Worked) : Judge St Worked := do
  let ⟨.val m t o, .val (.op at_ change (x :: args))⟩ := w | return w
  match provides x with
  | .itself => return w
  | .unknown what => noCode what (c.at_ n)
  | .copy place on p =>
    let some whole := throughCopy p change | noCode "a change of an array behind this property" (c.at_ n)
    return ⟨.val m t o, .val (.op at_ whole (ownerOf c.view.ty place on p :: args))⟩

/-- The call `n` of an operation of the language or the engine, one of `es`. -/
def operated (n : UInt32) (b : Before) (a : Option Worked) (es : List Builtin.Entry) (args : List Worked) : Judge St Worked := do
  let apply (recv : Option (Judge St View)) (xs : List Worked) : Judge St Worked := do
    let ⟨ss, ps⟩ := all xs
    let ⟨_, r⟩ ← Call.choiceOn c n recv (Call.entries n) ss
    applied c n (c.at_ n) r ps
  if es.any fun e => !(e.receiver (List.replicate e.vars .void)).isEmpty then
    match b.from_, a with
    | .value m, some x => do
      let w ← apply (some (look (.type m))) (x :: args)
      if ← changesIn b m then writtenBack c n w else return w
    | .bare, _ | .super, _ => apply (some (pure c.view)) (ownObject c n :: args)
    | _, _ => noCode "a method of the name of an enum" (c.at_ n)
  else
    let x ← apply none args
    -- A static function of the engine, behind a value.
    match a.bind Worked.exp?, x with
    | some a, ⟨.val m t o, .val e⟩ => return ⟨.val m t o, .val (behind a e)⟩
    | _, x => return x

/-- The call `n` of what `b` stands for, with the value `a` before the dot. -/
def called (n : UInt32) (b : Before) (a : Option Worked) (args : List Passed) : Judge St Worked := do
  let k ← look (.callee n)
  let at_ := c.at_ n
  let thing ← look (.thing b.node)
  if let .new x := thing then return ← created c n k x args
  if args.any (·.name.isSome) then noCode "an argument with a name" at_
  let args := args.map (·.value)
  let calls (to : Target) : Judge St Worked := do
    let some es := args.mapM Worked.exp? | lost c n
    value n k.result (.call at_ to es k.result.ty)
  let on := a.bind Worked.exp?
  match k.target with
  | .wrap w => match args with
    | [⟨s, p⟩] => return match w with
      | .some => ⟨.some n s, .some p⟩
      | .ok => ⟨.ok n s, .ok p⟩
      | .err => ⟨.err n s, .err p⟩
    | _ => lost c n
  | .oneOf es => operated c n b a es args
  | .method d _ C => do
    let (_, k) ← memberOf c n d (match C with | .cls _ as | .iface _ as => as | _ => [])
    calls (.dispatch (← receiver c b on) k d)
  | .direct d C => do
    let (_, k) ← memberOf c n d (match C with | .cls _ as => as | _ => [])
    if !(b.from_ matches .super) then lost c n
    calls (.super k d)
  | .static d => do
    let (_, k) ← memberOf c n d (match thing with | .decl _ as => as | _ => [])
    match b.from_ with
    | .value _ => calls (.chosen (← receiver c b on) k d)
    -- In the code of an object a bare name goes by the class of that (§2.6.3 point 2).
    | .bare => calls (if c.site.self then .chosen .self k d else .static k d)
    | .type _ | .super => calls (.static k d)
  | .create _ => lost c n
  | .build .. => noCode "a new struct or case" at_
  | .bind => noCode "`bind`" at_

mutual

def expr : Expr → Judge St Worked
  | .literal l v => literal c l.id v
  | .paren l e => do
    match ← expr e with
    -- All that is known of the inner node is known of this one.
    | ⟨.val _ t o, .val x⟩ => return ⟨.val l.id t o, .val x⟩
    | x => return x
  | .name l _ => do
    let some x ← named c { node := l.id } none | noCode "a type or a function as a value" (c.at_ l.id)
    return x
  | .ternary l bs last => do arms l.id (← expr last) bs
  | .unary l .negate (.literal _ .twoTo63) => value l.id (.builtin .int) (.const (.builtin .int) (.int (-9223372036854775808)))
  | .unary l op e => do
    let x ← expr e
    match op with
    | .not => value l.id (.builtin .bool) (.pick (← condition c x) (bool false) (bool true) (.builtin .bool))
    | op =>
      let ⟨_, r⟩ ← Operator.unaryOf c l.id e.id op [x.1]
      applied c l.id ⟨c.site.piece, .operator l.id 0⟩ r (.cons x.2 .nil)
  | .binary l first rest => do
    let x ← expr first
    let others := operands rest
    let along := chain l.id first.id 0 x rest
    let joined (and_ : Bool) : Judge St Worked := do
      value l.id (.builtin .bool) (connected and_ (← (x :: (← others)).mapM (condition c)))
    match rest with
    | (.and, _) :: _ => joined true
    | (.or, _) :: _ => joined false
    | _ => match Walk.nullIn first rest with
      | some (op, .both) => value l.id (.builtin .bool) (bool (op matches .equal))
      | some (op, .right) => isNone c l.id (op matches .equal) (← taken c first.id x)
      | some (op, .left) =>
        let ([(_, e)], [y]) := (rest, ← others) | lost c l.id
        isNone c l.id (op matches .equal) (← taken c e.id y)
      | none => along
  | .postfix l base ls => do
    let ordinary (b : UInt32) (ls : List Link) (go : Option Worked → Judge St Worked) : Judge St Worked := do
      go (← if isCalled ls then pure none else named c { node := b } none)
    let x ← match base, ls with
      -- The check looks at what stands in the brackets, and leaves nothing at the name.
      | .name b Front.Word.is_instance_of, _ => noCode "`is_instance_of`" (c.at_ b.id)
      | .name b Front.Word.preload, .call k as :: ls => do
        -- With something behind it the script is the name of its class (`Walk.ofScript`).
        let isClass ← match as, ls with
          | [.value (.literal _ (.string path))], _ :: _ => (· matches .script _) <$> (.fact (.resource (some c.site.decl.file) path) : Judge St _)
          | _, _ => pure false
        if isClass then links { node := k.id } none ls
        else do
          let args ← arguments false as
          links { node := k.id } (some (← called c k.id { node := b.id } none args)) ls
      | .name b _, ls => ordinary b.id ls fun a => links { node := b.id } a ls
      -- A member of `self` is one without anything before it.
      | .self _, .member m (some _) :: ls => ordinary m.id ls fun a => links { node := m.id } a ls
      | .super _, .member m (some _) :: ls =>
        if isCalled ls then links { node := m.id, from_ := .super } none ls else noCode "`super`" (c.at_ m.id)
      -- `super(...)`, of the function around.
      | .super b, ls => if isCalled ls then links { node := b.id, from_ := .super } none ls else noCode "`super`" (c.at_ b.id)
      | base, ls => do
        let x ← settled c base.id (← expr base)
        links { node := base.id } (some x) ls
    match x with
    | ⟨.val _ t o, .val x⟩ => return ⟨.val l.id t o, .val x⟩
    | x => return x
  | .self l => value l.id c.view (.self (c.at_ l.id) c.view.ty)
  | .super l => noCode "`super`" (c.at_ l.id)
  | .array l _ => noCode "an array that is written out" (c.at_ l.id)
  | .dict l _ => noCode "a dictionary that is written out" (c.at_ l.id)
  | .lambda l .. => noCode "a lambda" (c.at_ l.id)
  | .getNode l path => node c l.id path
  | .cast l e t => do
    let x ← taken c e.id (← expr e)
    -- Behind `as` stands no `T?`, so the result tells whether each value is one.
    let r ← look (.read l.id)
    let (sure, ours) ← tested c (Front.Written.ofType t).at_ x.type (match r.ty with | .option t => t | t => t)
    match r.ty with
    | .option t => do
      let some e := castOf (c.at_ l.id) sure ours t x | lost c l.id
      value l.id r e
    | t => value l.id r (seenAs (c.at_ l.id) t x)
  | .typeTest l negated e t => do
    let x ← taken c e.id (← expr e)
    let at_ := (Front.Written.ofType t).at_
    let t := (← look (.type at_)).ty
    let (sure, ours) ← tested c at_ x.type t
    if sure && x.type.peel.1 = 0 then value l.id (.builtin .bool) (behind (some x) (bool !negated))
    else
      let some e := castOf (c.at_ l.id) sure ours t x | lost c l.id
      value l.id (.builtin .bool) (isThere (c.at_ l.id) t (!negated) e)
  | .await l _ => noCode "`await`" (c.at_ l.id)
  | .type l _ | .hole l _ => lost c l.id

def operands : List (SyntaxKinds.BinaryOp × Expr) → Judge St (List Worked)
  | [] => pure []
  | (_, e) :: es => do return (← expr e) :: (← operands es)

/-- The operators of one node, from the left. `left` is the node on the left, and then `n` itself with the result
so far, which is `x`. -/
def chain (n left : UInt32) (i : Nat) (x : Worked) : List (SyntaxKinds.BinaryOp × Expr) → Judge St Worked
  | [] => return x
  | (op, e) :: es => do
    let y ← expr e
    let ⟨t, u⟩ ← Operator.binaryOf c n left e.id op i [x.1, y.1]
    let (o, operands) := operation c u (.cons x.2 (.cons y.2 .nil))
    chain n n (i + 1) (← value n t (.op ⟨c.site.piece, .operator n (.ofNat i)⟩ o operands)) es

/-- `v0 if c0 else ... else last`. -/
def arms (n : UInt32) (last : Worked) : List (Expr × Expr) → Judge St Worked
  | [] => return last
  | (v, k) :: bs => do
    let k ← condition c (← expr k)
    let v ← expr v
    let rest ← arms n last bs
    return ⟨.cond n v.1 rest.1, .cond k v.2 rest.2⟩

/-- The links behind `b`, which has the value `a`, if it has one. -/
def links (b : Before) (a : Option Worked) : List Link → Judge St Worked
  | [] => do
    let some x := a | noCode "a type or a function as a value" (c.at_ b.node)
    return x
  | .member l _ :: ls => do
    let next : Before := { node := l.id, from_ := if a.isSome then .value b.node else .type b.node }
    if isCalled ls then links next a ls
    else
      let base ← match a with
        | none => pure none
        | some x => match x.exp? with
          | some e => pure (some e)
          | none => lost c l.id
      links next (← named c next base) ls
  | .call l as :: ls => do
    let k ← look (.callee l.id)
    -- Where the arguments decide which signature it is, they keep their form until that is chosen.
    let args ← arguments (k.waits && !k.alone) as
    links { node := l.id } (some (← called c l.id b a args)) ls
  | .subscript l e :: ls => do
    if !((← look (.thing l.id)) matches .value) then noCode "type arguments" (c.at_ l.id)
    let some x := a | lost c l.id
    let i ← expr e
    let ⟨_, r⟩ ← Operator.subscriptOf c l.id b.node [x.1, i.1]
    links { node := l.id } (some (← applied c l.id (c.at_ l.id) r (.cons x.2 (.cons i.2 .nil)))) ls
  | .typeArgs l _ :: _ => noCode "type arguments" (c.at_ l.id)
  | .try_ l :: _ => noCode "`?` behind a value" (c.at_ l.id)

def arguments (waits : Bool) : List Arg → Judge St (List Passed)
  | [] => pure []
  | .value e :: as => do
    let x ← expr e
    let x ← if waits then pure x else settled c e.id x
    return { value := x } :: (← arguments waits as)
  | .named l x e :: as => do
    let y ← settled c e.id (← expr e)
    return { name := some (x.name, l.id), value := y } :: (← arguments waits as)

end

end

end Front.Build.Selected
