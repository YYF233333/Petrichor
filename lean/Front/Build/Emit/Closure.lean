module

public import Front.Build.Emit.Entry

public section

namespace Front.Build.Emit
open Front.Check.Program
open Types

def closure (f : Closure) : M (List CoreE.EEntry) := do
  let h := f.head
  let .func async req opt rest ret := h.type.ty | stop "a closure is of a function type"
  let together ← argsOf ⟨async, req, opt, rest, ret⟩
  let inputs := h.self.toList.map some ++ h.captures.map (·.x) ++ if together.isSome then [] else h.params.map some
  let names := inputs.map (fun x => (x.bind (f.vars[·]?)).elim "self" (·.name)) ++ together.toList.map fun _ => "args"
  let run (params : Locals) : M CoreE.Expr := do
    let mut env := { params with vars := [] }
    let mut before : Steps := {}
    for (id, i) in inputs.zipIdx do
      let a ← params.atom i
      match id with
      | some x => env := env.set x a
      | none =>
        let .var x := a | stop "the captured receiver has no name"
        if (← get).sigma.owns (← referTo h.cls) then
          let on ← fresh "on"
          before := { codes := [([on], .op (.view (← receiverOf h.cls)) [.atom a] .none)] }
          env := { env with self := some on }
        else env := { env with self := some x }
    if h.identity matches some (.method ..) then
      let [{ x := some x, type }] := h.captures | stop "a method of the engine has one receiver"
      if let some hold ← holdOf (← coreType type) then
        let on ← fresh "on"
        before := { codes := [([on], .op (.ask hold) [.atom (← env.atom x)] .none)] }
        env := env.set x (.var on)
    let there := env
    let one (at_ : Locals) (body : List Stm) : M CoreE.Expr := do
      (← stms f.vars body at_).ending fun _ => return .ret []
    let each : M CoreE.Expr := match together, f.bodies with
      | none, [body] => one there body
      | none, _ => stop "a closure has another number of bodies"
      | some all, bodies => do
        let args := CoreE.Expr.atom (← params.atom inputs.length)
        let on := if h.name matches .bind .. && (← get).sigma.owns all then CoreE.Expr.op .borrow [args] .none else args
        let arms ← bodies.zipIdx.mapM fun (body, i) => do
          let given := h.params.take (req.length + i)
          let xs ← given.mapM (freshLocal f.vars)
          return (s!"A{given.length}", xs, enclosed (← one (there.sets given xs) body))
        return .case on arms
    let code : M CoreE.Expr := do return before (← each)
    if h.name matches .bind .. then withReader placeless code else code

  let caller := Callee.closure h
  if !async || h.name matches .bind .. then return [← entry h.cls caller names run]
  let body := Callee.closureTask h
  let task ← entry h.cls body names run
  let start ← entry h.cls caller names fun params => do
    let offset := if h.self.isSome then 1 else 0
    let selfVal ← if h.self.isSome then do
      let v ← owned h.type.ty (.named (← params.atom 0))
      pure [v]
    else pure []
    let kept ← h.captures.zipIdx.mapM fun (cap, i) => do owned cap.type (.named (← params.atom (offset + i)))
    let argCount := if together.isSome then 1 else h.params.length
    let given ← params.exprs (List.range' (offset + h.captures.length) argCount)
    launch body (.task ret) params.ctx (selfVal ++ kept ++ given)
  return [task, start]

end Front.Build.Emit
