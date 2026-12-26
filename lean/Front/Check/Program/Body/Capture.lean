import Front.Check.Program.Context
import Front.Check.Function
import Front.Check.Tasks

/- The entry a lambda gets. Walk the uses in source order, including nested
lambdas: every enclosing function must pass these values on (§3.3 point 5).
The check has resolved each name and saved the types at the creation point. -/

namespace Front.Check.Program.Selected
open Types Out Syntax _root_.Check

def nameIn (name : String) : CoreK.Role → Option CodeName
  | .func => some (.func name)
  | .default i => some (.given name i)
  | .init => some (.init name)
  | .getter => some (.get name)
  | .setter => some (.set name)
  | .annotation _ => none

/-- A free local, or the receiver that an implicit or explicit use of `self` needs. -/
private def free (c : Cx) (scope : LambdaScope) (node : Raw) : Judge St (Option Capture) := do
  let self := some ({ x := none, type := c.view.ty } : Capture)
  match node.kind with
  | .selfExpr | .getNode => return self
  | .name =>
    if node.data matches .root none then return self
    let t ← Judge.look fun s : St => .ok (s.slot node.loc.id).thing.toOption
    match t with
    | some (.local x) =>
      if x ≥ scope.first then return none
      let some { type := .ok t, .. } := scope.locals[x]? | .stop (.syntax node.loc.id)
      return some ⟨some x, t.ty⟩
    | some (.decl d _) =>
      let some defn ← decl? d | .stop (.syntax node.loc.id)
      return if c.site.self && (defn.kind == .func || (defn.kind == .var && !defn.static) || defn.kind == .signal)
        then self else none
    | some (.host _ _ (.method f)) => return if f.static then none else self
    | some (.host _ _ (.prop ..)) | some (.host _ _ (.signal ..)) => return self
    | _ => return none
  | _ => return none

def lambdaHeads (c : Cx) (cls : DeclId) (name : CodeName) (lambdas : List (UInt32 × LambdaScope)) :
    Judge St (List (UInt32 × ClosureHead)) := do
  lambdas.zipIdx.mapM fun ((n, scope), i) => do
    let mut captures := []
    for node in (Stmt.rawPart scope.body).nodes do
      if let some cap ← free c scope node then
        unless captures.any (fun k : Capture => k.x == cap.x) do captures := captures ++ [cap]
    let args := (scope.locals.toList.drop scope.first).takeWhile (·.decl.kind == .param)
    let types ← args.mapM fun x => Judge.look fun _ : St => x.type
    let type := View.mkFunc false types [] none (← signed (Walk.root scope.body))
    return (n, { cls, name := .lambda name i, captures, params := List.range' scope.first args.length, type })

/-- A bind adapter appends the captured source values after the arguments
of the call. Only then do the conversions chosen in `Check.Bind` run. -/
def bindEntries (c : Cx) (cls : DeclId) (name : CodeName) (binds : List (UInt32 × BoundCall)) :
    Judge St (List (UInt32 × Closure)) := do
  binds.zipIdx.mapM fun ((n, plan), i) => do
    let at_ := c.at_ n
    let missing := Judge.refuse (.internal "binding a function with optional or variadic parameters") at_
    let .func false ps [] none r := plan.type.ty | missing
    let .func false all [] none _ := plan.fn | missing
    let [how] := plan.lands | missing
    let kept := plan.fn :: plan.kept
    let captures := kept.zipIdx.map fun (t, x) => Capture.mk (some x) t
    let params := List.range' kept.length ps.length
    let head : ClosureHead := { cls, name := .bind name i, captures, params, type := plan.type }
    let vars := (kept ++ ps).zipIdx.map fun (t, x) => Var.mk s!"a{x}" t
    let given := (params.zip ps).map fun (x, t) => Exp.var x t
    let tail := how.zipIdx.map fun (h, x) => Exp.op at_ { form := h.form } [.var (x + 1) h.source]
    let call : Form (plan.fn :: all) r := .row (Builtin.callValue plan.fn all r) (Builtin.Host.operands [] _)
    let run := Exp.op at_ { form := call } (.var 0 plan.fn :: given ++ tail)
    let body : List Stm := if r == .void then [.run run] else [.return_ (some run)]
    return (n, { head, vars, body })

end Front.Check.Program.Selected
