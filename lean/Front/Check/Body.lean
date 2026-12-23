import Front.Check.Initial

/-
A body by itself: what its code finds when it begins, and where it ends (§2.4, §3.2.2, §3.7.2).

- A **function** has its parameters as locals and gives what its declaration says. Its end can
  only be reached where it gives nothing.
- A **getter** gives the property's type, and a **setter** has the new value as its parameter.
- An **initial value** and a **default** are for the type of what they are the value of. A default
  can use the parameters before its own.

The code of each is an entry of the program (`Front.Check.Rows`): its locals from the operands
on, and the draft that comes out.
-/

namespace Check
open Types CoreK Out
open Syntax (Expr Params Param)
open Front (DeclView Decl BodyId ConstVal)

local infixr:60 " ≫ " => Step.seq

/-! ## What stands at the beginning -/

/-- A parameter: its name, the block that it belongs to by its node (§2.3.2), and its type. -/
structure Input where
  name : Option NameId
  node : UInt32
  type : Judge St View

def inputLocal (x : NameId) (node : UInt32) (t : Known View) : Local :=
  { decl := { name := x, kind := .param, node, block := node }, type := t, constant := .error (.syntax node), alias := .ok none }

/-- The parameters as locals, each a variable of the code. The entry has its own copies (§8.2.2), so
nobody else can take them away. -/
def Step.inputs (N : Names) (xs : List Input) : Step where
  run v s := xs.foldl (init := s) fun s x =>
    let (t, ds) := x.type.run v s
    let (val, s) := s.emit (match t with
      | .ok t => do
        let i ← N.id t.ty
        let y ← modifyGet (·.fresh ((x.name.map N.field).getD "p") i)
        return some ⟨t.ty, .ofVar t.ty y i⟩
      | .error _ => pure none : W (Option Any))
    match x.name with
    | none => s.say ds
    | some n => (s.declare (inputLocal n x.node t)
        { empty := .ok false, held := .ok {} } val).say ds
  keeps {v w s t} h l := by
    induction xs generalizing s t with
    | nil => exact l
    | cons x xs ih =>
      simp only [List.foldl_cons]
      refine ih ?_
      cases x.name with
      | none => exact (l.emit _ _).say (x.type.quiet h l)
      | some n =>
        have k : Local.Le (inputLocal n x.node (x.type.run v s).1) (inputLocal n x.node (x.type.run w t).1) :=
          ⟨rfl, fun _ e => x.type.known h l e, fun _ e => e, fun _ e => e⟩
        exact St.Le.say (St.Le.declare (l.emit _ _) k (fun _ e => e) (fun _ e => e) _ _) (x.type.quiet h l)

/-- The value of `self` for the code of an entry, which has it as an operand (§4.3.1 point 3). -/
def Cx.withSelf (c : Cx) : W Cx := do
  if !c.site.self then return c
  let t := Rows.receiver c.N c.view.ty
  let i ← c.N.id t
  let x ← modifyGet (·.fresh "self" i)
  return { c with self := some ⟨t, .ofVar t x i⟩ }

/-! ## Each kind of body -/

/-- The parameters of the function `d` before the `n`-th, by its declaration. -/
def inputsOf (d : DeclId) (block : UInt32) (ps : List Front.ParamDecl) : List Input :=
  ps.zipIdx.map fun (p, i) => { name := p.name, node := block, type := typeAt i }
where
  typeAt (i : Nat) : Judge St View := do
    match ← .item (.type d (.param i)) with
    | some t => return t
    | none => .stop (.item (.type d (.param i)))

/-- The type of a part of the declaration. -/
def partType (d : DeclId) (p : Front.Part) : Judge St View := do
  match ← .item (.type d p) with
  | some t => return t
  | none => .stop (.item (.type d p))

/-- Statements that give what `gives` says. An error that the end can be reached stands at `at_`. -/
def Cx.statements (c : Cx) (gives : Judge St View) (at_ : Place) (b : Syntax.Block) : Step :=
  Walk.body c (some gives) at_ b
    -- Where the end can be reached, the code ends there. Else nothing is behind this.
    ≫ { run := fun _ s => s.ends ⟨Walk.root b, .out⟩ (.ret []), keeps := fun _ l => l.ends _ _ _ }

/-- An expression whose value goes to a place of the type `t`. -/
def Cx.initial (c : Cx) (t : Judge St View) (e : Expr) : Step :=
  let c := { c with inside := { gives := some t } }
  c.returns e.id e.id (Walk.expr c e)

/-- What the call for an item says of `e` already (`Front.Check.Initial`): then nothing is said of
it again, and if the item failed, that is why there is no code. -/
def saidBefore (d : DeclId) (e : Decl) : Judge St Unit := do
  if !e.typed then let _ ← partType d .value
  if e.kind matches .const | .case then
    match ← .item (.const d) with
    | .failed => .stop (.item (.const d))
    | .value _ | .loose => return

/-- The code of a body of the declaration `d`, which is `e` and stands at `at_`. -/
def bodyStep (c : Cx) (d : DeclId) (e : Decl) (at_ : Place) : (r : CoreK.Role) → r.Tree → Step
  | .func, t => .inputs c.N (inputsOf d (Walk.root t) e.params) ≫ c.statements (partType d .result) at_ t
  | .getter, t => c.statements (partType d .value) at_ t
  | .setter, (ps, t) =>
    let x : Option NameId := match ps with | .present _ (.mk _ _ (some x) .. :: _) => some x.name | _ => none
    .inputs c.N [{ name := x, node := Walk.root t, type := partType d .value }] ≫ c.statements (pure .void) at_ t
  -- The number of a case is worked out as an item, and nothing runs for it.
  | .init, t => if e.kind == .case then .stay else c.initial (do saidBefore d e; partType d .value) t
  | .default i, t => .inputs c.N (inputsOf d 0 (e.params.take i)) ≫ c.initial (partType d (.param i)) t
  | .annotation _, .mk l _ _ as =>
    if as.isEmpty then .stay else c.unwritten "constants" l.id

/-- What the check of a body finds, on a writer that others have used before. `front` makes the
operands between `self` and the parameters. -/
def runBody (v : DeclView) (N : Names) (b : BodyId) (t : b.role.Tree) (code : Emit.Writer) (front : W Unit := pure ()) : St :=
  match v.decl? b.owner, (scopeEnv (σ := Unit) b.owner).run v () with
  | some e, (.ok Δ, _) =>
    let c := Cx.of v N (.body b) b.owner Δ
    let (c, code) := (do
      let i ← modifyGet fun w => let (c, tables) := w.tables.named "Ctx"; (c, { w with tables })
      let ctx ← modifyGet (·.fresh "ctx" i)
      modify ({ · with ctx })
      let c ← c.withSelf
      front
      let _ ← modifyGet (·.start)
      return c : W Cx) code
    -- Another name for a type has no value (§2.3.7).
    if e.kind == .const && !e.typed && !(v.item (.alias b.owner none) matches .value) then { code }
    else (bodyStep c b.owner e (declPlace v b.owner) b.role t).run v { code }
  | _, _ => { code }

end Check
