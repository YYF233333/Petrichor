import Types.Dec.Conv

/-
Building a value for a target, and the common type of sources without one.

Not written yet: problem P45 (lean/Problems/P45.json) replaces each `opaque`
by a definition and proves the goals about it.
-/

namespace Types

/-- Decides `Fits`. -/
opaque fits (H : Hier) (Δ : Env) (g : Src) (t : Ty) : Bool

/-- The common type of the sources, if they have one (`Common`). -/
opaque common (H : Hier) (Δ : Env) (gs : List Src) : Option Ty

end Types
