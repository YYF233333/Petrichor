module

public import Front.Build.Emit.Entry

public section

namespace Front.Build.Emit
open Front.Check.Program

def closure (f : Closure) : M CoreE.EEntry := do
  let h := f.head
  let inputs := h.captures.map (·.x) ++ h.params.map some
  let names := inputs.map fun x => (x.bind (f.vars[·]?)).elim "self" (·.name)
  entry h.cls (.closure h) names fun params => do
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

end Front.Build.Emit
