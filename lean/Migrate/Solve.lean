import Migrate.Ends
import Types.Dec.Order
import Types.Dec.Cap

/-
Computing one round of migration.

Not written yet: problem P47 (lean/Problems/P47.json) replaces each `opaque`
by a definition and proves the goals about it.
-/

namespace Migrate
open Types

/-- The choices an array holds, one per slot. -/
def choices (a : Array Choice) : Choices := fun s => a[s]?.getD .undecided

/-- The choices after a round, or nothing when the run is over. `a` holds one
choice per slot of `F`. -/
opaque round {P : Type} (H : Hier) (F : Facts P) (a : Array Choice) : Option (Array Choice)

end Migrate
