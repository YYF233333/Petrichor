module

public import Front.Check.Program.Context
public import Front.Check.Function
public import Front.Check.Tasks

public section

/- Nested uses count at every enclosing lambda (§3.3 point 5). -/

namespace Front.Check.Program.Selected
open Types Out Syntax _root_.Check

def nameIn (name : String) : CoreK.Role → Option CodeName
  | .func => some (.func name)
  | .default i => some (.given name i)
  | .init => some (.init name)
  | .getter => some (.get name)
  | .setter => some (.set name)
  | .annotation _ => none

private def free (c : Cx) (scope : LambdaScope) (node : Raw) : Judge St (Option Capture) := do
  let self := some ({ x := none, type := c.view.ty } : Capture)
  match node.kind with
  | .selfExpr | .getNode => return self
  | .callLink =>
    let some k ← Judge.look (fun s : St => .ok (s.slot node.loc.id).callee.toOption) | return none
    let .oneOf [e] _ := k.target | return none
    return if e.extra.isSome && c.lexicalObject.isSome then self else none
  | .name =>
    if node.data matches .root none then return if c.site.self then self else none
    let t ← Judge.look fun s : St => .ok (s.slot node.loc.id).thing.toOption
    match t with
    | some (.local x) =>
      if x ≥ scope.first then return none
      let some { type := .ok t, .. } := scope.locals[x]? | .stop (.syntax node.loc.id)
      return some ⟨some x, t.ty⟩
    | some (.decl d _) =>
      let some defn ← decl? d | .stop (.syntax node.loc.id)
      if defn.kind == .func && defn.static then
        let some owner := defn.parent | .stop (.syntax node.loc.id)
        return if ← c.selectsStatic owner then self else none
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
    let type ← look (.read n)
    let decl := c.site.decl
    let typeArgs : List Ty := (← paramsAt decl).map .param
    return (n, { cls, decl, typeArgs, name := .lambda name i, captures, params := List.range' scope.first args.length, type })

def bindEntries (c : Cx) (cls : DeclId) (name : CodeName) (binds : List (UInt32 × BoundCall)) :
    Judge St (List (UInt32 × Closure)) := do
  binds.zipIdx.mapM fun ((n, plan), i) => do
    let at_ := c.at_ n
    let missing := Judge.refuse (.internal "binding a function with optional or variadic parameters") at_
    let .func async ps [] none ret := plan.type.ty | missing
    let .func _ all [] none _ := plan.fn | missing
    let r := callResult async ret
    let [how] := plan.lands | missing
    let kept := plan.fn :: plan.kept
    let captures := kept.zipIdx.map fun (t, x) => Capture.mk (some x) t
    let params := List.range' kept.length ps.length
    let decl := c.site.decl
    let typeArgs : List Ty := (← paramsAt decl).map .param
    let head : ClosureHead := { cls, decl, typeArgs, name := .bind name i, captures, params, type := plan.type }
    let vars := (kept ++ ps).zipIdx.map fun (t, x) => Var.mk s!"a{x}" t
    let given := (params.zip ps).map fun (x, t) => Exp.var x t
    let tail := how.zipIdx.map fun (h, x) => Exp.op at_ { form := h.form } [.var (x + 1) h.source]
    let call : Form (plan.fn :: all) r := .row (Builtin.callValue plan.fn all r) (Builtin.Host.operands [] _)
    let run := Exp.op at_ { form := call } (.var 0 plan.fn :: given ++ tail)
    let body : List Stm := if r == .void then [.run run] else [.return_ (some run)]
    return (n, { head, vars, body })

/-- What the methods of the engine that are values enter. They are numbered behind the `first` binds. -/
def methodEntries (c : Cx) (cls : DeclId) (name : CodeName) (first : Nat) (methods : List (UInt32 × View × Op)) :
    Judge St (List (UInt32 × Closure)) := do
  methods.zipIdx.mapM fun ((n, type, call), i) => do
    let at_ := c.at_ n
    let receiver :: ps := call.wants | Judge.refuse (.internal "a method of the engine without a receiver") at_
    let decl := c.site.decl
    let typeArgs : List Ty := (← paramsAt decl).map .param
    let head : ClosureHead := {
      cls, decl, typeArgs, name := .bind name (first + i), captures := [⟨some 0, receiver⟩]
      params := List.range' 1 ps.length, type, receives := true }
    let vars := call.wants.zipIdx.map fun (t, x) => Var.mk s!"a{x}" t
    let run := Exp.op at_ call (call.wants.zipIdx.map fun (t, x) => .var x t)
    let body : List Stm := if call.gives == .void then [.run run] else [.return_ (some run)]
    return (n, { head, vars, body })

end Front.Check.Program.Selected
