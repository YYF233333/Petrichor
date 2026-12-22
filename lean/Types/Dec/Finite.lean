import Types.Proof.Subst

/-
Deciding whether a type has a value that can be built (§3.6.2).

Not written yet: problem P42 (lean/Problems/P42.json) replaces each `opaque`
by a definition and proves the goals about it.
-/

namespace Types

/-- Decides `Finite` for the parameters that `Φ` accepts. -/
opaque finite (H : Hier) (Φ : TypeParamId → Bool) (t : Ty) : Bool

end Types
