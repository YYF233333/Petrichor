module

public import Front.Build.Emit.Entry

public section

namespace Front.Build.Emit
open Front.Check.Program

def closure (f : Closure) : M (List CoreE.EEntry) := do
  let h := f.head
  let inputs := h.captures.map (·.x) ++ h.params.map some
  let names := inputs.map fun x => (x.bind (f.vars[·]?)).elim "self" (·.name)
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
    let code : M CoreE.Expr := do return before (← (← stms f.vars f.body env).ending fun _ => return .values [])
    if h.name matches .bind .. then withReader placeless code else code

  let caller := Callee.closure h
  let .func true _ _ _ ret := h.type.ty | return [← entry h.cls caller names run]
  if h.name matches .bind .. then return [← entry h.cls caller names run]
  let body := Callee.closureTask h
  let task ← entry h.cls body names run
  let start ← entry h.cls caller names fun params => do
    let kept ← h.captures.zipIdx.mapM fun (cap, i) => do owned cap.type (.named (← params.atom i))
    let given ← params.exprs (List.range' h.captures.length h.params.length)
    launch body (.task ret) params.ctx (kept ++ given)
  return [task, start]

end Front.Build.Emit
