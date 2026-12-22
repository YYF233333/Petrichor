import Types.Dec.Shape
import Types.Dec.Meet

/-
Deciding whether constraints hold, in a type and among type parameters.

Not written yet: problem P49 (lean/Problems/P49.json) replaces each `opaque`
by a definition and proves the goals about it.
-/

namespace Types

/-- Decides `WfTy`. -/
opaque wfTy (H : Hier) (Δ : Env) (t : Ty) : Bool

/-- Decides `WfEnv`. -/
opaque wfEnv (H : Hier) (Δ : Env) : Bool

end Types
