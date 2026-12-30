module

public import Front.Check.Program.Body.Back
public import Front.Check.Program.Body.Capture
public import Front.Check.Program.Body.Expand
public import Front.Check.Program.Body.Parts
public import Front.Check.Program.Context
public import Front.Check.Constant
import Front.Check.Decl.Annotation
public import Front.Check.Engine
public import Front.Check.Operator

public section

/-
The code of an expression that has been checked.

The checker leaves in its state what each name stands for, what each call goes to, which operation stands at a node
(`Key.chosen`) and what a place makes of a value (`Got.made`). Here the tree is gone through once more, and each
operation and conversion is taken from there, as `Front.Check.Constant` does for the value of a constant. None is chosen
here, and what a round of a loop has only tried is not there. The operands that the checker has seen have to be those
that stand here, or it is an error of the compiler (`lost`).

The state is the one behind the whole body. What was known only at a point of it, the step there has left at the node:
the type that a name is read as (`Key.read`), and what can come of a condition (`Key.outcome`).

What this has no code for is refused as `Issue.internal`, which says nothing against the source.
-/

namespace Front.Check.Program.Selected
open Types Out Syntax _root_.Check

/-- The compiler cannot make code of what stands here yet. -/
def noCode {α : Type} (what : String) (at_ : Out.Place) : Judge St α := .refuse (.internal what) at_

def field (whole : Ty) (x : String) (t : Ty) : Form [whole] t :=
  Builtin.of1 ⟨.str `field x⟩ (.arg 0)

/-- What an operation asks for beside its operands (§5.3.1), if it is there: the object of this code. -/
def ofLexical (c : Check.Cx) (at_ : Out.Place) (extra : Option Builtin.Extra) : Option Exp :=
  (c.extraOperand extra).map fun t => match t.ty with
    | .option u => if c.lexicalObject.isNone then .op at_ { form := (.row makeNone .nil : Form [] (.option u)) } []
      else .op at_ { form := (Builtin.of1 makeSome (.arg 0) : Form [u] (.option u)) } [.self at_ u]
    | t => .self at_ t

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

def isCalled : List Link → Bool
  | .call .. :: _ => true
  | _ => false

def bool (b : Bool) : Exp := .const (.builtin .bool) (.bool b)

/-- `and`, or `or`, of these conditions. The next one is only evaluated if those before it leave it open. -/
def connected (and_ : Bool) : List (Exp × Option Bool) → Exp
  | [] => bool and_
  | [(e, _)] => e
  | (e, known) :: es => if and_ then picked e known (connected and_ es) (bool false) (.builtin .bool)
    else picked e known (bool true) (connected and_ es) (.builtin .bool)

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
  debug : Bool
  classes : Option Classes := none
  closures : List (UInt32 × ClosureHead) := []
  /-- Each local and type once, the last one declared first. -/
  found : List Found := []
  /-- The locals whose first value comes by an assignment. Each is kept as a `t?`, which is `None` before that. -/
  late  : List LocalId := []

instance : Coe At Check.Cx := ⟨At.toCx⟩

section
variable (c : At)

/-- The value of the local `x`, a `t`. If its first one comes later, the check has seen that it is there (§3.7.1 point 1). -/
def localValue (x : LocalId) (t : Ty) (at_ : Option Out.Place := none) : Exp :=
  if c.late.contains x then .shown t (.var x (.option t) at_) else .var x t at_

/-- The first look at the code has said something else. -/
def lost {α : Type} (n : UInt32) : Judge St α := .refuse (.internal "the code does not follow from the check") (c.at_ n)

def value (n : UInt32) (t : View) (e : Exp) : Judge St Worked := do
  let o : Types.Origin ← if asksOrigin t then (·.origin) <$> look (.trace n) else pure {}
  return ⟨.val n t o, .val e⟩

/-- What stands before these links has no value of its own there: they call it, or have its type arguments. -/
def goesOn : List Link → Judge St Bool
  | .member l (some x) :: .call .. :: _ => do
    if !isRpc x.name then return false
    return ((← look (.thing l.id)) matches .remote _)
  | .subscript l _ :: _ => return !((← look (.thing l.id)) matches .value)
  | .typeArgs .. :: _ => pure true
  | .try_ l :: _ => return ((← look (.thing l.id)) matches .type _)
  | ls => pure (isCalled ls)

/-- `x`, which the node `n` gives, as its place takes it. -/
def taken (n : UInt32) (x : Worked) : Judge St Exp := do
  match ← look (.got n), x.exp? with
  | .made m, _ =>
    let some p := x.2.on m.shape | lost c n
    return built c.at_ m.build p
  | .val t, some e => if e.type = t.ty then return e else lost c n
  | _, _ => lost c n

/-- The same as an operand of something else. -/
def settled (n : UInt32) (x : Worked) : Judge St Worked := do
  let e ← taken c n x
  value n (← look (.type n)) e

def condition (x : Worked) : Judge St Exp :=
  match x.2.condition with
  | some e => pure e
  | none => lost c x.1.at_

/-- How the condition at `n` comes out, if the check has found that it does so only (§3.7.1 point 5). Where nothing
reaches it, it does not come out at all. -/
def known (n : UInt32) : Judge St (Option Bool) := do
  let (yes, no) ← look (.outcome n)
  return if yes == no then none else some yes

/-- The operands of `and` or `or`, each with its node, up to one that decides. -/
def evaluated (and_ : Bool) : List (UInt32 × Worked) → Judge St (List (Exp × Option Bool))
  | [] => return []
  | [(_, x)] => do return [(← condition c x, none)]
  | (n, x) :: xs => do
    let e ← condition c x
    let k ← known n
    if k == some !and_ then return [(e, k)]
    return (e, k) :: (← evaluated and_ xs)

/-! ## What belongs to a class -/

/-- The object that `b` is asked of, where `a` is the value before its dot. -/
def receiver (b : Before) (a : Option Exp) : Judge St Recv :=
  match b.from_, a with
  | .value _, some e => pure (.on e)
  | .bare, none | .super, none => if c.site.self then pure .self else lost c b.node
  | _, _ => lost c b.node

/-- The checked receiver as the engine takes it, also for a member of `self` written without a dot. -/
def hostReceiver (b : Before) (a : Option Exp) (t : Ty) : Judge St Exp := do
  let on ← receiver c b a
  let at_ := c.at_ b.node
  return seenAs at_ t (match on with | .self => .self at_ c.view.ty | .on e => e)

/-- `self` as an operand, at the place of the node `n`. -/
def ownObject (n : UInt32) : Worked := ⟨.val n c.view {}, .val (.self (c.at_ n) c.view.ty)⟩

/-- Supply the receiver of the field selected during lookup. -/
def cellOf (b : Before) (a : Option Exp) : FieldRef → Judge St Cell
  | .static field => pure (.static field)
  | .of slot => do return .of (← receiver c b a) slot

/-- `x`, whose type is that of the declaration, as what tests have shown of the name or member `n` (§3.7.1). What its place
makes of that comes later. -/
def projected (n : UInt32) (t : Ty) (x : Exp) : Judge St Exp := do
  if t = x.type then return x
  else if layers (x.type.peel.1 - t.peel.1) t = x.type then return .shown t x
  else
    let kept : Option Found := match x with
      | .var x .. | .shown _ (.var x ..) => c.found.find? fun f => f.x == x && f.type == t && f.holds
      | _ => none
    match kept with
    | some f => return .shown t (.var f.kept (.option t) (some (c.at_ n)))
    | none =>
      -- Inside an expression a native kind remains true of this Variant
      -- without retaining a binding across the test.
      if x.type.peel.2 == .variant && (t matches .builtin _) then
        let some v := castOf (c.at_ n) false false t x | lost c n
        return .shown t v
      noCode "what `is` shows here of the class of a variable" (c.at_ n)

def viewed (n : UInt32) (x : Exp) : Judge St Worked := do
  let read ← look (.read n)
  value n read (← projected c n read.ty x)

def lambda (n : UInt32) : Judge St Worked := do
  let some h := c.closures.lookup n | lost c n
  let captures ← h.captures.mapM fun cap => match cap.x with
    | none => pure (Exp.self (c.at_ n) cap.type)
    | some x => do projected c n cap.type (localValue c x (← look (.declared x)).ty)
  value n h.type (.closure (c.at_ n) h captures)

/-- Packed storage cannot be made read-only. A read from a constant gives
the caller its own copy (§4.4.4 point 2). -/
def constantRead (at_ : Out.Place) (e : Exp) : Exp :=
  if !Builtin.mayPack e.type then e else
  .op at_ { wants := [e.type], form := Builtin.of2 (Library.value_hand_out e.type) (.arg 0) (.bool false) } [e]

/-- Reading a resource sets up the class that declares the constant, and reading a script does not (§3.6.3 point 3). -/
def constantStarts (at_ : Out.Place) (t : Thing) (v : ConstVal) (e : Exp) : Judge St Exp := do
  let (some path, .decl d args) := (resource? v, t) | return e
  if (← .fact (.resource none path)) matches .script _ then return e
  let some owner := (← decl? d).bind (·.parent) | return e
  unless (← decl? owner).any (·.kind == .cls) do return e
  return .started at_ owner (args.map TyN.ty) e
where
  resource? : ConstVal → Option String
    | .preload _ path => some path
    | .some v | .ok v | .err v => resource? v
    | _ => none

/-- What the construction of `c` leaves empty and `given` does not have. -/
private def owed (c : DeclId) («given» : List DeclId) (v : DeclView) : Option (Issue × List Stand) :=
  match (v.item (.required c)).filter (!given.contains ·) with
  | [] => none
  | ds => some (.missingFields (ds.filterMap fun d => (v.decl? d).bind (·.name)), ds.map fun d => .code (declPlace v d))

/-- §5.1.2.2d2a: `C.new(...)`, whose arguments stand at `at_` and set `given` by name, gives what the construction
leaves empty. `Item.required` comes after every body (`DeclView.stratum`), so no step of a body can ask this. -/
private def filled_5_1_2_2 {σ : Type} (at_ : Out.Place) (c : DeclId) («given» : List DeclId) : Judge σ Unit :=
  .refuted (owed c given) at_

/-- `e` asks for a static function of the engine by the value `a`, or calls it with arguments that run before. An object has to be
there then, as for any other of its methods (§2.6.3 point 2). -/
def onLive (at_ : Out.Place) (a : Option Exp) (e : Exp) : Exp :=
  match a with
  | none => e
  | some a =>
  if !Builtin.Host.isObject a.type then behind (some a) e else
  let live (Γ : List Ty) (x : Form Γ a.type) : Form Γ .void :=
    .case (Builtin.of1 Library.rt_object_alive (Builtin.asObject a.type x)) .bool (.raise "ObjectFreed" (.cons .unit .nil))
  let late : Option Exp := do
    let .op at_ op args := e | none
    let rest ← operands? (a.type :: op.wants) 1 op.wants
    return .op at_ { op with wants := a.type :: op.wants, form := .seq (live _ (.arg 0)) (.on rest op.form) } (a :: args)
  late.getD (.after (.op at_ { form := live [a.type] (.arg 0) } [a]) e)

/-- `k` with the bodies of the library that it needs. -/
def instantiated (hasDefault : Ty → Bool) (k : Choice.Candidate) : Option Op := do
  return { form := ← Builtin.Container.expand k.items hasDefault (initialFor c.classes) k.wants k.form }

/-- An operation that has been chosen, and its operands as it takes them. -/
def used (hasDefault : Ty → Bool) : {ss : List Check.Shape} → {t : View} → Operator.Use ss t → PartsAll ss → Option (Op × List Exp)
  | _, _, .whole r, ps => return (← instantiated c hasDefault r.op, builds c.at_ r.how ps)
  | _, _, .items r, .cons p (.cons (.array ps) more) =>
    return (← instantiated c hasDefault r.op, builds c.at_ r.how ((PartsAll.cons p ps).append more))

/-- The `i`-th operation of the node `n`, which is on the operands `xs`, and the type of its result. -/
def chosen (n : UInt32) (i : Nat) (xs : List Worked) : Judge St (View × Op × List Exp) := do
  let o ← look (.chosen n i)
  let some ps := allOn xs o.operands | lost c n
  let v ← Judge.walk (fun v => .ok v)
  let some result := used c (fun t => Types.has v.hier c.Δ .default t) o.use ps | lost c n
  return (o.type, result)

/-- The read of the key `x` of `box`, which stands at `n` as `box.x`, and its operands. -/
def entry (n : UInt32) (x : NameId) (box : Exp) : Judge St (View × Op × List Exp) := do
  let (b, v) ← Literal.nameKey x
  chosen c n 0 [⟨.val n box.type.unnamed {}, .val box⟩, ⟨.val n (.builtin b) {}, .val (.const (.builtin b) v)⟩]

/-- The value of the name or member `b`; none if it stands for a type or a function. `a` is the value before its dot. -/
def named (b : Before) (a : Option Exp) : Judge St (Option Worked) := do
  let n := b.node
  let at_ := c.at_ n
  let t ← look (.thing n)
  let some f ← look (.found n) | return none
  let type := f.type.ty
  let e : Exp ← match f.source with
    | .itself =>
      if t matches .host _ _ (.method _) then noCode "this method of the engine as a value" at_
      return none
    | .method .. => do
      let some h := c.closures.lookup n | lost c n
      match h.captures with
      | [] => pure (onLive at_ a (.closure at_ h []))
      | [receiver] => do pure (.closure at_ h [← hostReceiver c b a receiver.type])
      | _ => lost c n
    | .operation _ extra _ => do
      let some h := c.closures.lookup n | lost c n
      pure (.closure at_ h (a.toList ++ (ofLexical c.toCx at_ extra).toList))
    | .structMethod .. => do
      let some h := c.closures.lookup n | lost c n
      pure (.closure at_ h [(match ← receiver c b a with | .self => .self at_ c.view.ty | .on e => e)])
    | .maker d .. => do
      let some h := c.closures.lookup n | lost c n
      -- No call of it could give these by name (§3.3 point 3).
      filled_5_1_2_2 ⟨c.site.piece, .name n⟩ d []
      pure (.closure at_ h [])
    | .script d _ => do
      -- Each class with type arguments has a script of its own there.
      if ← takesArguments d then noCode "a class with type parameters as a script" at_
      pure (.op at_ { wants := [], form := Builtin.classScript d } [])
    | .function fn => do
      let d := fn.decl
      let some defn ← decl? d | lost c n
      let some owner := defn.parent | lost c n
      -- A struct sets no class up and has no binding. Of its functions only a static one gets here (`Read.function`).
      let ofStruct := (← decl? owner).any (·.kind matches .struct_)
      let on ← if ofStruct then pure false else if !defn.static then pure true else match b.from_ with
        | .value _ => pure true
        | .bare => c.selectsStatic owner
        | _ => pure false
      let on ← if on then some <$> receiver c b a else pure none
      let f : Exp := .function at_ on owner fn
      pure (if ofStruct then behind a f else f)
    | .local_ x => do
      let v := localValue c x type (some at_)
      if (← look .locals)[x]?.any (·.kind == .const) then pure (constantRead at_ v) else pure v
    | .constant v => do
      if let some x := inlineConstant? at_ type v then
        if c.inConst then pure x else pure (behind a (← constantStarts at_ t v x))
      else
        let (d, ownerArgs) ← match t with
          | .decl d args => pure (d, args.map TyN.ty)
          | .type (.decl d _) | .type (.type (.enum_ (.script d) _)) => pure (d, [])
          | _ => noCode "a constant of this type" at_
        let some (owner, .field m true) := c.classes.bind (·.items.get? d) | noCode "a constant of this type" at_
        let field : ScriptField := { owner, decl := d, ownerArgs }
        let get ← match m.first with
          | .constant init => if c.inConst then pure init else pure (Exp.read at_ (.static field) type)
          | .loaded => pure (Exp.op at_ { wants := [], gives := type, form := .initial d ownerArgs } [])
          | _ => do
            let some make := frozenContainer? at_ type v | lost c n
            pure (.shared at_ field make)
        let start := !c.inConst && !(m.first matches .constant _) && (!Folding.ready v || holdsContainer v)
        let get := if start then Exp.started at_ owner ownerArgs get else get
        pure (behind a (constantRead at_ get))
    | .free g _ => pure (behind a (.op at_ { form := g } []))
    | .component g _ => match a with
      | some a => pure (.op at_ { form := g } [a])
      | none => lost c n
    | .self => pure (.self at_ type)
    | .runtime => match t with
      | .part i _ => do
        let some base := a | lost c n
        let .record names _ := base.type | lost c n
        let some name := names[i]? | lost c n
        let row : _root_.Check.Row [base.type] type := ⟨.str `field (← .fact (.text name))⟩
        pure (.op at_ { wants := [base.type], form := Builtin.of1 row (.arg 0) } [base])
      | .decl d args => do
        let some { kind := .signal, parent := some owner, name := some x, .. } ← decl? d | lost c n
        pure (.signal at_ (← receiver c b a) owner (← .fact (.text x)) type (args.map TyN.ty))
      | .autoload x _ => pure (.read at_ (.autoload x) type)
      | .singleton (.engine k) => pure (.read at_ (.singleton k) type)
      | .host (.cls (.engine k)) s (.signal _) => do
        let row : _root_.Check.Row [Builtin.object] type := ⟨.num (.num `signal.engine k.toNat) s.toNat⟩
        let op : Op := { wants := [Builtin.object], form := Builtin.of1 row (.arg 0) }
        pure (.op at_ op [← hostReceiver c b a Builtin.object])
      | .key x => do
        let some box := a | lost c n
        let (_, op, es) ← entry c n x box
        pure (.op at_ op es)
      | _ => lost c n
    | .nodeOwner _ g => do
      pure (.op at_ { form := g } [← hostReceiver c b a Builtin.nodeTy])
    | .variable_ ref => do
      let x ← cellOf c b a ref
      match x with
      | .static .. => pure (behind a (.read at_ x type))
      | _ => pure (.read at_ x type)
    | .field _ x => do
      let on ← receiver c b a
      let base := match on with | .self => Exp.self at_ c.view.ty | .on e => e
      unless base.type matches .struct_ .. do lost c n
      pure (.op at_ { form := field base.type (← .fact (.text x)) type } [base])
    | .case => do
      let .decl d _ := t | lost c n
      let some x := (← decl? d).bind (·.name) | lost c n
      pure (.op at_ { wants := [], form := assemble type (← .fact (.text x)) [] } [])
  some <$> viewed c n e

/-- What the links `ls` stand on, at `b` behind the value `a`: the value of `b`, or still `a` where they go on with the name. -/
def reached (b : Before) (a : Option Worked) (ls : List Link) : Judge St (Option Worked) := do
  if ← goesOn ls then return a
  match a with
  | none => named c b none
  | some x => match x.exp? with
    | some e => named c b (some e)
    | none => lost c b.node

/-- A search on a literal evaluates the items before its arguments.
The chosen comparison takes the key first, as it does for `key in [...]`.
Reorder only references to the values already evaluated (§4.1.1). -/
def behindItems (n : Nat) (op : Op) (args : List Exp) : Option (Op × List Exp) := do
  let { wants := key :: ts, gives, form, .. } := op | none
  let x :: es := args | none
  let Γ := ts.take n ++ key :: ts.drop n
  let rec rest : Nat → (us : List Ty) → Option (Forms Γ us)
    | _, [] => some .nil
    | i, u :: us => return .cons (← operand? Γ (if i < n then i else i + 1) u) (← rest (i + 1) us)
  let call := Form.on (.cons (← operand? Γ n key) (← rest 0 ts)) form
  return ({ wants := Γ, gives, form := call, method := true }, es.take n ++ x :: es.drop n)

/-- Its result. An error of it stands at `at_`. -/
def operation (n : UInt32) (i : Nat) (at_ : Out.Place) (xs : List Worked) (method : Bool := false) : Judge St Worked := do
  let (t, op, es) ← chosen c n i xs
  value n t (.op at_ { op with method } es)

def literal (n : UInt32) (v : Syntax.Literal) : Judge St Worked := do
  match v with
  | .int x => value n (.builtin .int) (.const (.builtin .int) (.int x))
  | .float x => value n (.builtin .float) (.const (.builtin .float) (.float x))
  | .bool x => value n (.builtin .bool) (bool x)
  | .stringName x => value n (.builtin .stringName) (.const (.builtin .stringName) (.stringName x))
  | .nodePath x => value n (.builtin .nodePath) (.const (.builtin .nodePath) (.nodePath x))
  | .string x =>
    let (b, v) ← Check.Literal.text n x
    value n (.builtin b) (.const (.builtin b) v)
  | .none | .null => return ⟨.none n, .none⟩
  | .twoTo63 => lost c n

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

/-- Whether each value of the type `is` is of the type that is written at `at_`, and whether a reference inside of it has a
binding (`cast`). -/
def tested (at_ : UInt32) (is : Ty) : Judge St (Bool × Bool) := do
  let (_, u) := Operator.peel is
  let some p ← look (.probe at_) | lost c at_
  let ours ← match u with
    | .cls (.script d) _ => (·.isSome) <$> decl? d
    | .iface .. => pure true
    | _ => pure false
  return (p matches .sure, ours)

def typeTest (n at_ : UInt32) (negated : Bool) (x : Exp) : Judge St Worked := do
  let t := (← look (.type at_)).ty
  let (sure, ours) ← tested c at_ x.type
  if sure && x.type.peel.1 = 0 then value n (.builtin .bool) (behind (some x) (bool !negated))
  else
    let some e := castOf (c.at_ n) sure ours t x | lost c n
    value n (.builtin .bool) (isThere (c.at_ n) t (!negated) e)

/-! ## Calls -/

/-- An argument of a call, with its name and the node of that if it has one. -/
structure Passed where
  name  : Option (NameId × UInt32) := none
  value : Worked

/-- `x = e` writes to the same member that supplied the target type of `e`. -/
def given (k : Callee) (x : NameId) (n : UInt32) (e : Exp) : Judge St Given := do
  let some target := k.sets.lookup x | lost c n
  return .mk ⟨c.site.piece, .name n⟩ target.member e

/-- §6.6.3.1: what the root's class leaves empty and no scene can store has to be given where the scene is instantiated.
A variable that the host finds by its name can come from the file, so of that one nothing is certain here. -/
private def filled_6_6_3_1 {σ : Type} (at_ : Out.Place) (c : DeclId) («given» : List DeclId) : Judge σ Unit :=
  .refuted (fun v => owed c («given» ++ (v.item (.required c)).filter (isOpen v)) v) at_
where
  isOpen (v : DeclView) (d : DeclId) : Bool :=
    (v.decl? d).any fun e => e.annotations.any fun a =>
      let note : String := v.fact (.text a)
      note == "reflect" || Check.exportName note

/-- `C.new(args)` at `n`, which goes to `k`. -/
def created (n : UInt32) (k : Callee) (d : DeclId) (args : List Passed) : Judge St Worked := do
  let mut es := []
  let mut sets := []
  for a in args do
    let some e := a.value.exp? | lost c n
    match a.name with
    | none => es := es ++ [e]
    | some (y, m) => sets := sets ++ [← given c k y m e]
  -- An error in the source, which no step of the check can see (`filled_5_1_2_2`).
  filled_5_1_2_2 (c.at_ n) d (sets.filterMap fun | .mk _ (.member field) _ => some field.decl | _ => none)
  value n k.result (.new (c.at_ n) d es sets k.result.ty)

def constructed (n : UInt32) (k : Callee) (fields : List DeclId) (tag : Option NameId)
    (args : List Passed) : Judge St Worked := do
  let names := (k.fields.map (·.1)).zip fields
  let some given := args.mapM fun a => do
    let (x, _) ← a.name
    return (← names.lookup x, ← a.value.exp?) | lost c n
  let tag ← match tag with | some x => Judge.fact (.text x) | none => pure ""
  let layout := fields.zip (k.params.map (·.ty))
  let some form := construct k.result.ty tag layout given | lost c n
  value n k.result (.op (c.at_ n) { form, handsOver := true, inConst := c.inConst } (given.map Prod.snd))

/-- `w`, the call at `n` of a method that changes its first operand in place. If a property gives a copy for that, the property
gets it back (§4.3.2 point 3). -/
def writtenBack (n : UInt32) (w : Worked) : Judge St Worked := do
  let ⟨.val m t o, .val (.op at_ change (x :: args))⟩ := w | return w
  match provides x with
  | .itself => return w
  | .unknown what => noCode what (c.at_ n)
  | .item _ saved =>
    let some whole := throughItem change | lost c n
    return ⟨.val m t o, .val (.op at_ whole (saved :: args))⟩
  | .copy place on p =>
    let some whole := throughCopy p change | noCode "a change of an array behind this property" (c.at_ n)
    return ⟨.val m t o, .val (.op at_ whole (ownerOf c.view.ty place on p :: args))⟩

/-- The call `n` of an operation of the language or the engine, which does this with the value before the dot. -/
def operated (n : UInt32) (b : Before) (a : Option Worked) (receiver : Check.Receiver) (args : List Worked) : Judge St Worked := do
  let apply := fun xs => operation c n 0 (c.at_ n) xs (method := receiver != .unused || !(b.from_ matches .bare))
  match receiver, b.from_, a with
  | .unused, _, a =>
    let x ← apply args
    -- A static function of the engine, behind a value.
    match x with
    | ⟨.val m t o, .val e⟩ => return ⟨.val m t o, .val (onLive (c.at_ n) (a.bind Worked.exp?) e)⟩
    | x => return x
  | .changed, .value _, some x => writtenBack c n (← apply (x :: args))
  | .read, .value _, some x => apply (x :: args)
  | _, .bare, _ | _, .super, _ => apply (ownObject c n :: args)
  | _, _, _ =>
    let what ← match ← look (.thing b.node) with
      | .host _ x (.method _) => do pure s!"the method `{← .fact (.text x)}` on this receiver"
      | _ => pure "a method on this receiver"
    noCode what (c.at_ n)

def remote (n : UInt32) (send : NameId) (name : String) (node : Exp) (args : List Exp) : Judge St Exp := do
  let at_ := c.at_ n
  let row := Builtin.Host.call Word.Node send
  let sent (ts : List Ty) (f : Form (Builtin.nodeTy :: ts) Builtin.errorTy) : Exp :=
    .op at_ { form := .seq f .unit, method := true } (seenAs at_ Builtin.nodeTy node :: args)
  let ts := args.map Exp.type
  if send == Word.rpc_id then
    let .builtin .int :: rest := ts | lost c n
    return sent (.builtin .int :: rest) (.row ⟨row⟩ (.cons (.arg 0)
      (.cons (.arg 1) (.cons (.text name .name) (.cons (Builtin.gathered _ 2) .nil)))))
  return sent ts (Builtin.of3 ⟨row⟩ (.arg 0) (.text name .name) (Builtin.gathered _ 1))

/-- The call `n` of what `b` stands for, with the value `a` before the dot. -/
def called (n : UInt32) (b : Before) (a : Option Worked) (args : List Passed) : Judge St Worked := do
  let k ← look (.callee n)
  let at_ := c.at_ n
  if let .create x := k.target then return ← created c n k x args
  if let .build fields tag := k.target then return ← constructed c n k fields tag args
  if let (true, .cls (.script d) _) := (k.setsMembers, k.result.ty) then
    filled_6_6_3_1 at_ d (k.sets.filterMap fun (_, s) => match s.member with | .member field => some field.decl | _ => none)
  if args.any (·.name.isSome) then noCode "an argument with a name" at_
  let args := args.map (·.value)
  let calls (to : Target) : Judge St Worked := do
    let some es := args.mapM Worked.exp? | lost c n
    value n k.result (.call at_ to es)
  let on := a.bind Worked.exp?
  match k.target with
  | .remote send name => do
    let some es := args.mapM Worked.exp? | lost c n
    value n k.result (← remote c n send name (on.getD (.self at_ c.view.ty)) es)
  | .wrap w => match args with
    | [⟨s, p⟩] => return match w with
      | .some => ⟨.some n s, .some p⟩
      | .ok => ⟨.ok n s, .ok p⟩
      | .err => ⟨.err n s, .err p⟩
    | _ => lost c n
  | .observe _ => operated c n b a .unused args
  | .connection .. | .unpack => operated c n b a .read args
  | .oneOf es receiver => do
    let [e] := es | operated c n b a receiver args
    let (some t, some extra) := (c.extraOperand e.extra, ofLexical c.toCx at_ e.extra) | operated c n b a receiver args
    operated c n b a receiver (⟨.val n t {}, .val extra⟩ :: args)
  | .method owner d => do calls (.dispatch (← receiver c b on) owner d)
  | .direct owner d => calls (.super owner d)
  | .static owner d true => do calls (.chosen (← receiver c b on) owner d)
  | .static owner d false => calls (.static owner d)
  | .structMethod d false => do calls (.structMethod d (some (← receiver c b on)))
  | .structMethod d true => do
    let some es := args.mapM Worked.exp? | lost c n
    value n k.result (behind on (.call at_ (.structMethod d none) es))
  | .create _ | .build .. => lost c n
  | .bind => do
    let some (.bind plan) ← Judge.look (fun s : St => .ok (s.slot n).nested) | lost c n
    let some h := c.closures.lookup n | lost c n
    let some fn := on | lost c n
    let some parts := allOn args plan.shapes | lost c n
    value n h.type (.closure at_ h (fn :: builds c.at_ plan.build parts))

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
    | _ => operation c l.id 0 ⟨c.site.piece, .operator l.id 0⟩ [x]
  | .binary l first rest => do
    let x ← expr first
    let others := operands rest
    let along := chain l.id 0 x rest
    let joined (and_ : Bool) : Judge St Worked := do
      let nodes := first.id :: rest.map (·.2.id)
      value l.id (.builtin .bool) (connected and_ (← evaluated c and_ (nodes.zip (x :: (← others)))))
    match rest with
    | (.and, _) :: _ => joined true
    | (.or, _) :: _ => joined false
    | _ => match ← look (.absence l.id) with
      | some (.known b) => value l.id (.builtin .bool) (bool b)
      | some (.test n f) => do
        let operand ← if n == first.id then pure x else do
          let [y] ← others | lost c l.id
          pure y
        value l.id (.builtin .bool) (.op ⟨c.site.piece, .operator l.id 0⟩ { form := f } [← taken c n operand])
      | none => along
  | .postfix l base ls => do
    let ordinary (b : UInt32) (ls : List Link) (go : Option Worked → Judge St Worked) : Judge St Worked := do
      go (← reached c { node := b } none ls)
    let x ← match base, ls with
      -- The check looks at what stands in the brackets, and leaves nothing at the name.
      | .name _ Front.Word.is_instance_of, [.call k [.value e, .value t]] => do
        let x ← expr e
        if ← instanceType t.id then typeTest c l.id t.id false (← taken c e.id x)
        else operation c k.id 0 (c.at_ k.id) [← settled c e.id x, ← expr t]
      | .name _ Front.Word.preload, .call k _ :: ls => do
        if ← preloadedType k.id then links { node := k.id } (← reached c { node := k.id } none ls) ls
        else do
          let ⟨_, t, .whole call⟩ ← look (.chosen k.id 0) | lost c k.id
          let .row _ (.cons (.text path _) .nil) := call.op.form | lost c k.id
          let x ← value k.id t (.op (c.at_ k.id) { wants := [], gives := t.ty, form := Builtin.preloaded t.ty path } [])
          links { node := k.id } (some x) ls
      | .name b _, ls => ordinary b.id ls fun a => links { node := b.id } a ls
      | .type b _, ls => links { node := b.id, from_ := .type b.id } none ls
      -- A member of `self` is one without anything before it.
      | .self _, .member m (some _) :: ls => ordinary m.id ls fun a => links { node := m.id } a ls
      | .super _, .member m (some _) :: ls =>
        if ← goesOn ls then links { node := m.id, from_ := .super } none ls else noCode "`super`" (c.at_ m.id)
      -- `super(...)`, of the function around.
      | .super b, ls => if isCalled ls then links { node := b.id, from_ := .super } none ls else noCode "`super`" (c.at_ b.id)
      | base, ls => do
        let baseValue ← expr base
        let ordinary := do links { node := base.id } (some (← settled c base.id baseValue)) ls
        match ls with
        | .member .. :: .call k (.value e :: extra) :: tail =>
          if ← _root_.Check.Constant.byItems k.id then
            let .array _ items := baseValue.1 | lost c k.id
            let from_ ← match extra with
              | [] => pure []
              | [.value i] => do pure [← settled c i.id (← expr i)]
              | _ => lost c k.id
            let (t, op, args) ← chosen c k.id 0 ((← expr e) :: baseValue :: from_)
            let some (op, args) := behindItems items.length op args | lost c k.id
            let x ← value k.id t (.op (c.at_ k.id) op args)
            links { node := k.id } (some (← if tail.isEmpty then pure x else settled c k.id x)) tail
          else ordinary
        | _ => ordinary
    match x with
    | ⟨.val _ t o, .val x⟩ => return ⟨.val l.id t o, .val x⟩
    | x => return x
  | .self l => value l.id c.view (.self (c.at_ l.id) c.view.ty)
  | .super l => noCode "`super`" (c.at_ l.id)
  | .array l es => do
    let ⟨ss, ps⟩ := allParts (← exprs es)
    return ⟨.array l.id ss, .array ps⟩
  | .dict l es => do
    let (ks, vs) ← entries es
    let ⟨ks, ps⟩ := allParts ks
    let ⟨vs, qs⟩ := allParts vs
    return ⟨.dict l.id ks vs, .dict ps qs⟩
  | .lambda l .. => lambda c l.id
  | .getNode l path => node c l.id path
  | .cast l e t => do
    let x ← taken c e.id (← expr e)
    let at_ := (Front.Written.ofType t).at_
    let t := (← look (.type at_)).ty
    let r ← look (.read l.id)
    -- Behind `as` stands no `T?`, so the result tells whether each value is one.
    if r.ty = t then value l.id r (seenAs (c.at_ l.id) t x)
    else
      let (sure, ours) ← tested c at_ x.type
      let some e := castOf (c.at_ l.id) sure ours t x | lost c l.id
      value l.id r e
  | .typeTest l negated e t => do
    typeTest c l.id (Front.Written.ofType t).at_ negated (← taken c e.id (← expr e))
  | .await l e => do
    let x ← taken c e.id (← expr e)
    let r ← look (.read l.id)
    let name := match x.type with
      | .task _ => `task.wait
      | .signal .. => `signal.wait
      | _ => `signal.wait_raw
    let row : _root_.Check.Row [x.type] r.ty := ⟨name⟩
    value l.id r (.op (c.at_ l.id) { form := (Builtin.of1 row (.arg 0) : Form [x.type] r.ty) } [x])
  | .type l _ | .hole l _ => lost c l.id

def exprs : List Expr → Judge St (List Worked)
  | [] => pure []
  | e :: es => do return (← expr e) :: (← exprs es)

/-- The keys of a dictionary that is written out, and its values. -/
def entries : List DictEntry → Judge St (List Worked × List Worked)
  | [] => pure ([], [])
  | .entry _ k v :: es => do
    let k ← expr k
    let v ← expr v
    let (ks, vs) ← entries es
    return (k :: ks, v :: vs)
  | .named l x v :: es => do
    let k ← literal c l.id (.string x)
    let v ← expr v
    let (ks, vs) ← entries es
    return (k :: ks, v :: vs)
  | .missing l :: _ => lost c l.id

def operands : List (SyntaxKinds.BinaryOp × Expr) → Judge St (List Worked)
  | [] => pure []
  | (_, e) :: es => do return (← expr e) :: (← operands es)

/-- The operators of one node, from the `i`-th on. `x` is what stands on the left of it, the result so far. -/
def chain (n : UInt32) (i : Nat) (x : Worked) : List (SyntaxKinds.BinaryOp × Expr) → Judge St Worked
  | [] => return x
  | (_, e) :: es => do
    chain n (i + 1) (← operation c n i ⟨c.site.piece, .operator n (.ofNat i)⟩ [x, ← expr e]) es

/-- `v0 if c0 else ... else last`. -/
def arms (n : UInt32) (last : Worked) : List (Expr × Expr) → Judge St Worked
  | [] => return last
  | (v, k) :: bs => do
    let known ← known k.id
    let k ← condition c (← expr k)
    let v ← expr v
    let rest ← arms n last bs
    return ⟨.cond n v.1 rest.1, .cond k known v.2 rest.2⟩

/-- The links behind `b`, which has the value `a`, if it has one. -/
def links (b : Before) (a : Option Worked) : List Link → Judge St Worked
  | [] => do
    let some x := a | noCode "a type or a function as a value" (c.at_ b.node)
    return x
  | .member l _ :: ls => do
    let next : Before := { node := l.id, from_ := if a.isSome then .value b.node else .type b.node }
    links next (← reached c next a ls) ls
  | .call l as :: ls => do
    let k ← look (.callee l.id)
    -- Where the arguments decide which signature it is, they keep their form until that is chosen.
    let args ← if k.items then itemsOf as else arguments k.open_ as
    let x ← called c l.id b a args
    links { node := l.id } (some (← if ls.isEmpty then pure x else settled c l.id x)) ls
  | .subscript l e :: ls => do
    match ← look (.thing l.id) with
    | .value => do
      let some x := a | lost c l.id
      links { node := l.id } (some (← operation c l.id 0 (c.at_ l.id) [x, ← expr e])) ls
    -- The function has the type arguments, and the same receiver as without them.
    | .decl .. => do
      let next := { b with node := l.id }
      links next (← reached c next a ls) ls
    | .type _ => links { node := l.id, from_ := .type l.id } none ls
    | _ => noCode "type arguments" (c.at_ l.id)
  | .typeArgs l _ :: ls => do
    match ← look (.thing l.id) with
    | .decl .. => do
      let next := { b with node := l.id }
      links next (← reached c next a ls) ls
    | .type _ => links { node := l.id, from_ := .type l.id } none ls
    | _ => noCode "type arguments" (c.at_ l.id)
  | .try_ l :: ls => do
    if (← look (.thing l.id)) matches .type _ then
      return ← links { node := l.id, from_ := .type l.id } none ls
    let some e := a.bind Worked.exp? | lost c l.id
    let some (.plan exit always) ← look (.tried l.id) | lost c l.id
    let t ← look (.read l.id)
    let x ← value l.id t (.try_ (c.at_ l.id) e t.ty { form := exit } always)
    links { node := l.id } (some (← if ls.isEmpty then pure x else settled c l.id x)) ls

/-- The items of the array that is the only argument, as arguments. -/
def itemsOf : List Arg → Judge St (List Passed)
  | [.value e] => itemsIn e
  | _ => return []

def itemsIn : Expr → Judge St (List Passed)
  | .array _ es => passed es
  | .paren _ e => itemsIn e
  | e => lost c e.id

def passed : List Expr → Judge St (List Passed)
  | [] => pure []
  | e :: es => do return { value := ← settled c e.id (← expr e) } :: (← passed es)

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

end Front.Check.Program.Selected
