import Types.Dec.Meet

/-
Deciding conversion, comparison and `as`.

Not written yet: problem P44 (lean/Problems/P44.json) replaces each `opaque`
by a definition and proves the goals about it.
-/

namespace Types

/-- The rule by which `s` converts to `t`, if one does (`Conv`). -/
opaque conv (H : Hier) (Δ : Env) (o : Origin) (s t : Ty) : Option ConvKind

/-- Decides `Eqable`. -/
opaque eqable (H : Hier) (Δ : Env) (o o' : Origin) (s t : Ty) : Bool

/-- Decides `Orderable`. -/
opaque orderable (H : Hier) (Δ : Env) (s t : Ty) : Bool

/-- Decides `Encodes`. -/
opaque encodes (H : Hier) (Δ : Env) (o : Origin) (t : Ty) : Bool

/-- The type of `e as t` for `e` of type `s`, if it is legal (`CastsTo`). -/
opaque castsTo (H : Hier) (Δ : Env) (s t : Ty) : Option Ty

end Types
