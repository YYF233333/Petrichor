module

public import Front.Build.Emit.Entry

public section

namespace Front.Build.Emit
open Front.Check.Program
open Types

def closure (f : Closure) : M (List CoreE.EEntry) := do
  let h := f.head
  let sig := h.sig
  let isBind := h.name matches .bind ..
  let together ← argsOf sig
  let inputs := h.self.toList.map some ++ h.captures.map (·.x) ++ if together.isSome then [] else h.params.map some
  let names := inputs.map (fun x => (x.bind (f.vars[·]?)).elim "self" (·.name)) ++ together.toList.map fun _ => "args"
  let run (params : Locals) : M CoreE.Expr := do
    let mut env := { params with vars := [] }
    let mut before : Steps := {}
    let ownFn ← if h.self.isSome then some <$> funcTypeOf sig else pure none
    let wantFn ← if h.self.isSome then some <$> coreType h.type.ty else pure none
    for (id, i) in inputs.zipIdx do
      let a ← params.atom i
      match id with
      | some x =>
        if h.self == some x && ownFn != wantFn then
          let some want := wantFn | stop "a closure has a type"
          let viewTy ← if sig.async && !isBind then pure want else type (.borrow want)
          let v ← fresh "self"
          before := before ++ { codes := [([v], .op (.view viewTy) [.atom a] .none)] }
          env := env.set x (.var v)
        else
          env := env.set x a
      | none =>
        let .var x := a | stop "the captured receiver has no name"
        if (← get).sigma.owns (← referTo h.cls) then
          let on ← fresh "on"
          before := before ++ { codes := [([on], .op (.view (← receiverOf h.cls)) [.atom a] .none)] }
          env := { env with self := some on }
        else env := { env with self := some x }
    if h.identity matches some (.method ..) then
      let [{ x := some x, type }] := h.captures | stop "a method of the engine has one receiver"
      if let some hold ← holdOf (← coreType type) then
        let on ← fresh "on"
        before := before ++ { codes := [([on], .op (.ask hold) [.atom (← env.atom x)] .none)] }
        env := env.set x (.var on)
    let there := env
    let one (at_ : Locals) (body : List Stm) : M CoreE.Expr := do
      (← stms f.vars body at_).ending fun _ => return .ret []
    let each : M CoreE.Expr := match together, f.bodies with
      | none, [body] => one there body
      | none, _ => stop "a closure has another number of bodies"
      | some all, bodies => do
        let args := CoreE.Expr.atom (← params.atom inputs.length)
        let on := if isBind && sig.rest.isNone && (← get).sigma.owns all then CoreE.Expr.op .borrow [args] .none else args
        let fixedParams := if sig.rest.isSome then h.params.dropLast else h.params
        let restParam := if sig.rest.isSome then h.params.getLast? else none
        let arms ← bodies.zipIdx.mapM fun (body, i) => do
          let given := fixedParams.take (sig.req.length + i)
          let xs ← given.mapM (freshLocal f.vars)
          let armEnv := there.sets given xs
          match sig.rest, restParam with
          | some w, some rx =>
            if i == sig.opt.length then
              let seg ← fresh "rest"
              if isBind then
                return (s!"A{given.length}", xs ++ [seg], enclosed (← one (armEnv.set rx (.var seg)) body))
              else
                let arr ← freshLocal f.vars rx
                let paramTy := (f.vars[rx]?.map (·.type)).getD (.array w)
                let makeArr ← arrayOfSeg w paramTy (.atom (.var seg))
                return (s!"A{given.length}", xs ++ [seg], enclosed (.let_ [arr] makeArr (← one (armEnv.set rx (.var arr)) body)))
            else
              return (s!"A{given.length}", xs, enclosed (← one armEnv body))
          | _, _ =>
            return (s!"A{given.length}", xs, enclosed (← one armEnv body))
        return .case on arms
    let code : M CoreE.Expr := do return before (← each)
    if isBind then withReader placeless code else code

  let caller := Callee.closure h
  if !sig.async || isBind then return [← entry h.cls caller names run]
  let body := Callee.closureTask h
  let task ← entry h.cls body names run
  let start ← entry h.cls caller names fun params => do
    let offset := if h.self.isSome then 1 else 0
    let selfVal ← if h.self.isSome then do
      let own ← funcTypeOf sig
      let (copy, _) ← request { types := [("T", own)] } "value.copy"
      pure [.op (.ask copy) [.atom (← params.atom 0)] (← here)]
    else pure []
    let kept ← h.captures.zipIdx.mapM fun (cap, i) => do owned cap.type (.named (← params.atom (offset + i)))
    let argCount := if together.isSome then 1 else h.params.length
    let given ← params.exprs (List.range' (offset + h.captures.length) argCount)
    launch body (.task sig.ret) params.ctx (selfVal ++ kept ++ given)
  return [task, start]

end Front.Build.Emit
