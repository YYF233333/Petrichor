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

/-- The variable `x` of the class `k`, which is `e` and no static one. `direct`: past its setter. -/
def ofVar (x k : DeclId) (e : Decl) (args : List View) (t : View) (direct : Bool) : Dest :=
  let C : Ty := .cls (.script k) (args.map TyN.ty)
  if e.setter.isSome && !direct then .setter x k C t.ty else .slot x k C t.ty

/-- Writes `a` in the object `on`, for the node `n`. -/
def write (c : Cx) (n : UInt32) (on a : Any) (d : Dest) : W Unit := do
  let loc := c.loc n
  match d with
  | .slot x k C t => if let some v := a.2.checked t then Rows.write c.N x k C on v loc
  | .setter x k C t =>
    let on ← Rows.place c.N C true loc on
    if let some v := a.2.checked t then
      let _ ← (Rows.call x (.slot `set k C) (some on.1) { req := [t], result := .void } [t] c.N).run c.N (.cons on.2 (.cons v .nil)) loc
  | .host p =>
    let ⟨_, on⟩ ← Read.asIs c n p.on on
    let (some on, some v) := (on.checked p.on, a.2.checked p.type.ty) | return
    let _ ← p.form.run c.N loc (.cons on (.cons v .nil))

/-- The member `x` of a new object of the type `t`, whose name stands at `n`, and what goes there. -/
def named (c : Cx) (n : UInt32) (t : View) (x : NameId) : Judge St (Dest × View) := do
  let at_ : Place := ⟨c.site.piece, .name n⟩
  match ← member c.site n t x with
  | .decl d args =>
    let some e ← decl? d | .stop (.syntax n)
    let some k := e.parent | .stop (.syntax n)
    if e.static then .refuse (.namedArg x) at_
    if e.kind != .var then .refuse (.notWritable .const) at_
    let u ← Read.typeAt d .value args
    return (ofVar d k e args u false, u)
  | .host (.cls _) _ (.prop _ none ..) => .refuse (.notWritable .readonly) at_
  | .host (.cls (.engine k)) x (.prop _ (some u) _ set index _) => return (.host (← Engine.setter k x u set index), u)
  -- Of a script in another language (§7.3.1).
  | .host (.cls _) _ (.prop ..) => Check.unwritten "engine" (c.at_ n)
  | _ => .refuse (.notWritable .const) at_

end Dest

end Check
