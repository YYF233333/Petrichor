module

public import Front.Build.Emit.Entry

public section

/-
The properties that interfaces ask for (§2.6.3 point 4).

Each has a slot for the read, `I.self.x.get`, and one for the write unless it is `@readonly`. What a class puts there is an
entry of its own, which gets to the variable or the property of the engine that serves, and converts the value. No code of
the program runs in it, so it counts no layer of calls, and its steps have no place of their own: an error is one of the
read or write that came through the slot.
-/

namespace Front.Build.Emit
open Front.Check.Program
open Types

/-- The slots of the property `a` of an interface. -/
def slotsAsked (a : Asked) : M Unit := standing ⟨.decl a.decl, .name 0⟩ do
  discard <| contractOf (.slot (.get a.decl))
  if a.writes then discard <| contractOf (.slot (.set a.decl))

/-- `m`. Where it stops at a step without a place, that is at `p`. -/
def orAt {α : Type} (p : Out.Place) (m : M α) : M α := do
  try m catch e => throw { e with at_ := e.at_ <|> some p }

/-- What the class `c` has in the slots of the property that `s` serves. -/
def serving (c : Class) (s : Serve) : M (List CoreE.EEntry) := orAt ⟨.decl c.decl, .name 0⟩ do
  let some a := (← read).checked.classes.asked? s.asked | stop "a class serves for a property that no interface asks for"
  -- Whoever changes it in place through the interface takes it for the very one (`Selected.provides`), and this can be a copy.
  if s.by_ matches .prop _ && a.type matches .array _ | .dict .. | .builtin .bareArray | .builtin .bareDict then
    stop "an interface with an array or a dictionary that a property of the engine gives is not supported yet"
  let turned (ctx : CoreE.EVar) (o : Option Op) (v : Val) : M Val := match o with
    | none => return v
    | some o => form ctx o.form #[v]
  let slot (via : Via) (names : List String) (code : Locals → M CoreE.Expr) : M CoreE.EEntry := do
    -- The row rests on the slot, whether any code here gets to it or not.
    implement c.decl (← contractOf (.slot via)).2.name (.impl c.decl via)
    entry c.decl (.impl c.decl via) names code
  let get ← slot (.get a.decl) [] fun env => do
    let is := (s.read.bind (·.wants.head?)).getD a.type
    return enclosed (← owned a.type (← turned env.ctx s.read (← fetch env.toScope (← env.toScope.object) s.by_ is)))
  if !a.writes then return [get]
  let set ← slot (.set a.decl) ["to"] fun env => do
    let to ← turned env.ctx s.write { code := .atom (← env.atom 0) }
    store env.toScope (← env.toScope.object) s.by_ ((s.write.map (·.gives)).getD a.type) to
  return [get, set]

end Front.Build.Emit
