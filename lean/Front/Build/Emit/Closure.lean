import Front.Build.Emit.Entry

namespace Front.Build.Emit
open Front.Check.Program

/-- The context is followed by the captures, lent by the function value,
then the arguments. A captured `self` is one of these ordinary values.
The body uses it as an unowned receiver (§8.2.1). -/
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
    return before (← (← stms f.vars f.body env).ending fun _ => return .values [])

end Front.Build.Emit
