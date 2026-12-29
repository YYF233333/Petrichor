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
  | .memberLink =>
    -- `t.cancel` as a value.
    let found ← Judge.look fun s : St => .ok (s.slot node.loc.id).found.toOption.join
    return if found.any (·.source matches .operation _ (some _) _) && c.lexicalObject.isSome then self else none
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
      return if c.site.self && (defn.kind == .func || (defn.kind == .var && !defn.static) || defn.kind == .field || defn.kind == .signal)
        then self else none
    | some (.host _ _ (.method f)) => return if f.static then none else self
    | some (.host _ _ (.prop ..)) | some (.host _ _ (.signal ..)) => return self
    | _ => return none
  | _ => return none

def lambdaHeads (c : Cx) (cls : DeclId) (name : CodeName) (lambdas : List (UInt32 × LambdaScope)) :
    Judge St (List (UInt32 × ClosureHead)) := do
  lambdas.zipIdx.mapM fun ((n, scope), i) => do
    let mut captures := []
    let mut usesSelf := false
    let defaultNodes := scope.defaults.flatMap fun
      | some e => e.raw.nodes
      | none => []
    for node in defaultNodes ++ (Stmt.rawPart scope.body).nodes do
      if let some selfId := scope.self then
        if node.kind == .name then
          if let some (.local x) ← Judge.look (fun s : St => .ok (s.slot node.loc.id).thing.toOption) then
            if x == selfId then usesSelf := true
      if let some cap ← free c scope node then
        if cap.x.isNone && (c.view matches .struct_ ..) then
          Judge.refuse (.internal "a lambda that uses the \"self\" of a struct") (c.at_ node.loc.id)
        unless captures.any (fun k : Capture => k.x == cap.x) do captures := captures ++ [cap]
    let args := (scope.locals.toList.drop scope.first).takeWhile (·.decl.kind == .param)
    let type ← look (.read n)
    let .func async _ _ rest ret := type.ty | .stop (.syntax n)
    let fixedArgs := if rest.isSome then args.dropLast else args
    let fixedDefaults := if rest.isSome then scope.defaults.dropLast else scope.defaults
    let least := (fixedDefaults.takeWhile Option.isNone).length
    let fixedTys ← fixedArgs.mapM fun l => match l.type with | .ok t => pure t.ty | .error r => .stop r
    let sig : FuncSig := { async, req := fixedTys.take least, opt := fixedTys.drop least, rest, ret }
    let decl := c.site.decl
    let typeArgs : List Ty := (← paramsAt decl).map .param
    let self := if usesSelf then scope.self else none
    return (n, { cls, decl, typeArgs, name := .lambda name i, captures, params := List.range' scope.first args.length, sig, type, self })

inductive Forward where
  | bind (plan : BoundCall)
  | method (type : View) (which : Identity) (calls : List Op)
  | operation (type : View) (kept : List Ty) (calls : List Op)
  | structMethod (type : View) (on : Ty) (fn : FuncUse)
  | maker (type : View) (cls : DeclId) (args : List Ty) (sig : FuncSig)

/-- `e` as a `t` that is above its type. -/
def seenAs (at_ : Out.Place) (t : Ty) (e : Exp) : Exp :=
  let x : Form [e.type] e.type := .arg 0
  if e.type = t then e else .op at_ { form := Builtin.asType t x } [e]

def forwardEntries (c : Cx) (cls : DeclId) (name : CodeName) (forwards : List (UInt32 × Forward)) :
    Judge St (List (UInt32 × Closure)) := do
  let decl := c.site.decl
  let typeArgs : List Ty := (← paramsAt decl).map .param
  forwards.zipIdx.mapM fun ((n, forward), i) => do
    let at_ := c.at_ n
    let entry (kept ps : List Ty) (sig : FuncSig) (type : View) (identity : Option Identity) (runs : List Exp) (binds : Bool := false) :
        UInt32 × Closure :=
      let captures := kept.zipIdx.map fun (t, x) => Capture.mk (some x) t
      let params := List.range' kept.length ps.length
      let head : ClosureHead := { cls, decl, typeArgs, name := .bind name i, captures, params, sig, type, identity, binds }
      let vars := (kept ++ ps).zipIdx.map fun (t, x) => Var.mk s!"a{x}" t
      let bodies : List (List Stm) := runs.map fun run => if run.type == .void then [.run run] else [.return_ (some run)]
      (n, { head, vars, bodies })
    -- The type can be one above that of the calls, which are for each number of arguments.
    let seen (kept : List Ty) (type : View) (which : Option Identity) (calls : List (List Ty × (List Exp → Exp))) := do
      let .func async req opt none ret := type.ty | Judge.refuse (.internal "a function with variadic parameters as a value") at_
      let ps := req ++ opt
      let result := callResult async ret
      let runs ← (List.range' req.length (opt.length + 1)).mapM fun j => do
        let some (wants, call) := calls.find? (·.1.length == kept.length + j) | .stop (.syntax n)
        let run := call <| (wants.zip (kept ++ ps)).zipIdx.map fun ((t, u), x) => seenAs at_ t (.var x u)
        return if result == .void then run else seenAs at_ result run
      return entry kept ps { async, req, opt, rest := none, ret } type which runs
    match forward with
    | .method type which calls =>
      let some full := calls.getLast? | .stop (.syntax n)
      seen (if which matches .method .. then full.wants.take 1 else []) type (some which) (calls.map fun call => (call.wants, .op at_ call))
    | .operation type kept calls => seen kept type none (calls.map fun call => (call.wants, .op at_ call))
    | .structMethod type on fn =>
      let ps := fn.sig.req ++ fn.sig.opt
      if fn.sig.rest.isSome then Judge.refuse (.internal "a function with variadic parameters as a value") at_
      seen [on] type none <| (List.range' fn.sig.req.length (fn.sig.opt.length + 1)).map fun j =>
        (on :: ps.take j, fun es => .call at_ (.structMethod fn (es.head?.map .on)) es.tail)
    | .maker type d args sig =>
      let ps := sig.req ++ sig.opt
      seen [] type (some (.new (.script d) args)) <| (List.range' sig.req.length (sig.opt.length + 1)).map fun j =>
        (ps.take j, fun es => .new at_ d es [] sig.ret)
    | .bind plan =>
      let .func async req opt rest ret := plan.fn | .stop (.syntax n)
      let sig := plan.sig
      let own := sig.req
      let left := sig.opt
      let r := callResult async ret
      let kept := plan.fn :: plan.kept
      let paramTy (i : Nat) : Option Ty := (req ++ opt)[i]? <|> rest
      let runs ← plan.lands.zipIdx.mapM fun (how, j) => do
        let given := ((own ++ left).take (own.length + j)).zipIdx.map fun (t, x) => Exp.var (kept.length + x) t
        let tail := how.zipIdx.map fun (h, x) => Exp.op at_ { form := h.form } [.var (x + 1) h.source]
        if let (some w, true) := (sig.rest, j == left.length) then
          let restVar := kept.length + (own ++ left).length
          let tailTys := how.map (·.target)
          let call : Form (plan.fn :: (own ++ left) ++ [.array w] ++ tailTys) r :=
            .row ⟨.num `func.call_rest (own ++ left).length⟩ (Builtin.Host.operands [] _)
          return Exp.op at_ { form := call } (.var 0 plan.fn :: given ++ [.var restVar (.array w)] ++ tail)
        else
          let some ps := (List.range (given.length + tail.length)).mapM paramTy | .stop (.syntax n)
          let call : Form (plan.fn :: ps) r := .row (Builtin.callValue plan.fn ps r) (Builtin.Host.operands [] _)
          return Exp.op at_ { form := call } (.var 0 plan.fn :: given ++ tail)
      let allParams := own ++ left ++ sig.rest.toList.map TyN.array
      return entry kept allParams sig plan.type none runs (binds := true)

end Front.Check.Program.Selected
