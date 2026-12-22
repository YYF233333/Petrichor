import Migrate.Spec
import Types.Dec.Shape

/-
Checking the premise on facts when a round reads them.

Not written yet: problem P48 (lean/Problems/P48.json) replaces each `opaque`
by a definition and proves the goals about it.
-/

namespace Migrate
open Types

/-- Decides `WfFacts`. -/
opaque factsOk {P : Type} (H : Hier) (F : Facts P) : Bool

end Migrate
