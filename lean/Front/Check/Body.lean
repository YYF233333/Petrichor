import Front.Check.Initial

/-
A body by itself: what its code finds when it begins, and where it ends (§2.4, §3.2.2, §3.7.2).

- A **function** has its parameters as locals and gives what its declaration says. Its end can
  only be reached where it gives nothing.
- A **getter** gives the property's type, and a **setter** has the new value as its parameter.
- An **initial value** and a **default** are for the type of what they are the value of. A default
  can use the parameters before its own.

The caller takes the reports from the resulting state.
-/

namespace Check
open Types CoreK Out
open Syntax (Expr Params Param)
open Front (DeclView Decl BodyId ConstVal)

local infixr:60 " ≫ " => Step.seq

/-! ## Each kind of body -/

/-- The type of a part of the declaration. -/
def partType (d : DeclId) (p : Front.Part) : Judge St View := do
  match ← .item (.type d p) with
  | some t => return t
  | none => .stop (.item (.type d p))

/-- Statements that give what `gives` says. An error that the end can be reached stands at `at_`. -/
def Cx.statements (c : Cx) (gives : Judge St View) (at_ : Place) (b : Syntax.Block) : Step :=
  Walk.body c (some gives) at_ b

/-- An expression whose value goes to a place of the type `t`. -/
def Cx.initial (c : Cx) (t : Judge St View) (e : Expr) : Step :=
  let c := { c with inside := { gives := some t } }
  c.returns e.id e.id (Walk.expr c e)

/-- What the call for an item says of `e` already (`Front.Check.Initial`): then nothing is said of
it again, and if the item failed, there is nothing else to check. -/
def saidBefore (d : DeclId) (e : Decl) : Judge St Unit := do
  if !e.typed then let _ ← partType d .value
  if e.kind matches .const | .case then
    match ← .item (.const d) with
    | .failed => .stop (.item (.const d))
    | .value _ | .loose => return

/-- The code of a body of the declaration `d`, which is `e` and stands at `at_`. -/
def bodyStep (c : Cx) (d : DeclId) (e : Decl) (at_ : Place) : (r : CoreK.Role) → r.Tree → Step
  | .func, t => .inputs (inputsOf d (Walk.root t) e.params) ≫ c.statements (partType d .result) at_ t
  | .getter, t => c.statements (partType d .value) at_ t
  | .setter, (ps, t) =>
    let x : Option NameId := match ps with | .present _ (.mk _ _ (some x) .. :: _) => some x.name | _ => none
    .inputs [{ name := x, node := Walk.root t, type := partType d .value }] ≫ c.statements (pure .void) at_ t
  -- The number of a case is worked out as an item, and nothing runs for it.
  | .init, t => if e.kind == .case then .stay else c.initial (do saidBefore d e; partType d .value) t
  | .default i, t => earlier d e i ≫ c.initial (partType d (.param i)) t
  | .annotation _, .mk l _ _ as =>
    if as.isEmpty then .stay else c.unwritten "constants" l.id

/-- The facts and diagnostics from checking the body `b` of the declaration `e` in `c`, and the tree whose nodes they
speak of, which is `t` as `Front.Check.Group` puts it. Who goes through the body again to use them takes that one. -/
def runIn (c : Cx) (v : DeclView) (b : BodyId) (e : Decl) (t : b.role.Tree) : b.role.Tree × St :=
  let t := b.role.grouped t
  -- Another name for a type has no value (§2.3.7).
  if e.kind == .const && !e.typed && !(v.item (.alias b.owner none) matches .value) then (t, {})
  else (t, (bodyStep c b.owner e (declPlace v b.owner) b.role t).run v {})

/-- The original tree supplies source positions. The grouped tree is paired with
the state whose slots refer to its nodes. Both the summary and the selected code
consume this result, including when the body failed. -/
inductive Inspection (b : BodyId) where
  | missing
  | blocked (why : Reason) (reports : List Diag)
  | ready (decl : Decl) (context : Cx) (source tree : b.role.Tree) (state : St) (reports : List Diag)

def inspectBody (v : DeclView) (b : BodyId) (source : b.role.Tree) : Inspection b :=
  match v.decl? b.owner, (scopeEnv (σ := Unit) b.owner).run v () with
  | none, _ => .missing
  | _, (.error r, ds) => .blocked r ds
  | some e, (.ok Δ, ds) =>
    let c := Cx.ofBody v b Δ
    let (tree, state) := runIn c v b e source
    .ready e c source tree state (ds ++ once false state.reports.reverse)
where
  /-- Keep the first missing check and all source diagnostics. -/
  once (seen : Bool) : List Diag → List Diag
    | [] => []
    | d :: ds => if d.issue matches .internal _ then if seen then once true ds else d :: once true ds else d :: once seen ds

end Check
