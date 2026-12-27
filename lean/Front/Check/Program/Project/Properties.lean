module

public import Front.Check.Program.Contract
public import Front.Check.Conv
public import Front.Check.Engine
public import Front.DeclNames

public section

/-
The properties that interfaces ask for, and what each class has for them (§2.6.3 point 4): a variable of its own or of a
class above, or else a property of the engine. The check has found that the member serves. What is left is which one it
is, and how its types become those that are asked for.
-/

namespace Front.Check.Program
open Types Out

/-- The operation that makes a `t` of an `s`. The rules on overriding ask for one that is an assignment. -/
def turned (v : DeclView) (at_ : Place) (s t : Ty) (Δ : Env := []) : Except Reason (Option Op) :=
  if s = t then .ok none else
  match ((Check.convert { at_, Δ, is := s, wants := t } s t).run v {}).1 with
  | .ok (some h) => .ok (some { form := h.unary })
  | _ => .error (.internal at_)

/-- The variable `d` of an interface. -/
def askedOf (v : DeclView) (d : DeclId) (e : Decl) (n : NameId) : Except Reason Asked := do
  let some t := v.item (.type d .value) | .error (.item (.type d .value))
  return { decl := d, name := v.text n, type := t.ty, writes := !e.annotations.contains Word.readonly }

/-- The property `n` that the engine has on the objects of the class `c`. -/
def engineProperty? (v : DeclView) (c : DeclId) (n : NameId) : Option HostProp :=
  match v.fact (.hostMember (.cls (.engine (nativeBase v.hier (.script c)))) n) with
  | some (some (.engine owner), .prop t w get set i) => some (Check.Engine.propertyInfo owner n t w get set i)
  | _ => none

/-- What the objects of `c` have for `a`. None if there is nothing: then `c` is `@abstract`. -/
def serveOf (v : DeclView) (cs : Classes) (c : Class) (a : Asked) : Option (Except Reason Serve) :=
  let at_ := declPlace v c.decl
  let serve (by_ : Slot) (read : Ty) (write : Option Ty) (rows : String × String) : Except Reason Serve := do
    let write ← match a.writes, write with
      | false, _ => pure none
      | true, some t => turned v at_ a.type t
      | true, none => .error (.internal at_)
    return { asked := a.decl, by_, read := ← turned v at_ read a.type, write, rows }
  match cs.variable? c a.name with
  | some (k, m) =>
    let row := (Sym.of k.name (.member m.name)).text
    some (serve (m.slot k.decl) m.type (some m.type) (row, row))
  | none => (engineProperty? v c.decl (v.name a.name)).map fun p =>
    let row (m : Option NameId) : String := m.elim "" fun m => s!"engine.call.{v.text p.owner}.{v.text m}"
    serve (.prop p) p.read p.write (row p.get, row p.set)

/-- Only where the answer is not that of its base: the class declares the variable, or the interface is not above its base. -/
def servesOf (v : DeclView) (cs : Classes) (c : Class) : List (Except Reason Serve) :=
  if c.isIface then [] else
  let before := ((c.base.bind cs.find?).map fun b => (cs.demands b).map (·.2.decl)).getD []
  let new := (cs.demands c).filter fun (_, a) => c.members.any (·.name == a.name) || !before.contains a.decl
  new.filterMap fun (_, a) => serveOf v cs c a

end Front.Check.Program
