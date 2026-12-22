import Types.Proof.Subst

/-
Deciding whether a type has a capability (§3.6.1).

Not written yet: problem P41 (lean/Problems/P41.json) replaces each `opaque`
by a definition and proves the goals about it.
-/

namespace Types

/-- Decides `Has`. -/
opaque has (H : Hier) (Δ : Env) (P : Facet) (t : Ty) : Bool

end Types
