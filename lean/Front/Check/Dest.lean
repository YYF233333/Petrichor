import Front.Check.Read

/-
A member of an object as a place that a value goes to: in `obj.x = v` (§3.5.5), and by its name in
`C.new(x = v)` and `scene.instantiate(x = v)` (§5.1.2 point 2).
-/

namespace Check
open Types CoreK Out
open Front (Decl)

inductive Dest where
  /-- What the variable `x` of the class `k` has, in an object of the type `C`. -/
  | slot (x k : DeclId) (C t : Ty)
  | setter (x k : DeclId) (C t : Ty)
  | host (s : Engine.Setter)

namespace Dest

/-- What goes there. -/
def type : Dest → Ty
  | .slot _ _ _ t | .setter _ _ _ t => t
  | .host p => p.type.ty

/-- Writes `a` in the object `on`, for the node `n`. `early`: what the object keeps, if it was changed where
it is; then there is nothing left to write. -/
def write (c : Cx) (n : UInt32) (on a : Any) (d : Dest) (early : Option Any := none) : W Unit := do
  let loc := c.loc n
  match d with
  | .slot x k C t =>
    let some v := a.2.checked t | lost n ()
    Rows.write c.N x k C on v loc
  | .setter x k C t =>
    let ⟨R, on⟩ ← Rows.place c.N C true loc on
    let some v := a.2.checked t | lost n ()
    let set := Rows.call x (.slot `set k C) (some R) { req := [t], result := .void } [t]
    match early.bind (·.2.checked (.option t)) with
    | none => let _ ← (set c.N).run c.N (.cons on (.cons v .nil)) loc
    | some e =>
      let f : Form [.option t, R, t] .void := .case (.arg 0) (fun _ => .option)
        (.cons (.row set (.cons (.arg 1) (.cons (.arg 2) .nil))) (.cons .unit .nil))
      let _ ← f.run c.N loc (.cons e (.cons on (.cons v .nil)))
  | .host p =>
    let ⟨_, on⟩ ← Read.asIs c.N loc p.on on
    let (some on, some v) := (on.checked p.on, a.2.checked p.type.ty) | lost n ()
    let _ ← p.form.run c.N loc (.cons on (.cons v .nil))

/-- The member `x` of a new object of the type `t`, whose name stands at `n`, and what goes there. -/
def named (c : Cx) (n : UInt32) (t : View) (x : NameId) : Judge St (Dest × View) := do
  let at_ : Place := ⟨c.site.piece, .name n⟩
  match ← member c.site n t x with
  | .decl d args =>
    let some e ← decl? d | .stop (.syntax n)
    let some k := e.parent | .stop (.syntax n)
    if e.static then
      -- An object has no such member, so it is told which it has.
      let own ← (← .fact (.members k)).filterMapM fun d => do
        return (← decl? d).bind fun e => if e.kind == .var && !e.static then e.name else none
      .refuse (.namedArg x (some own)) at_
    if e.kind != .var then .refuse (.notWritable .const) at_
    let u ← Read.typeAt d .value args
    let C : Ty := .cls (.script k) (args.map TyN.ty)
    return (if e.setter.isSome then .setter d k C u.ty else .slot d k C u.ty, u)
  | .host (.cls _) _ (.prop _ none ..) => .refuse (.notWritable .readonly) at_
  | .host (.cls (.engine k)) x (.prop _ (some u) _ set index _) => return (.host (← Engine.setter k x u set index), u)
  -- Of a script in another language (§7.3.1).
  | .host (.cls _) _ (.prop ..) => Check.unwritten "engine" (c.at_ n)
  | _ => .refuse (.notWritable .const) at_

end Dest

end Check
