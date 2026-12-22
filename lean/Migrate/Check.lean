import Migrate.Spec
import Types.Dec.Shape

namespace Migrate
open Types

/-- Decides `WfFacts`. Hiding interfaces makes the shape check reject them
wherever they occur, without looking up their declarations. -/
def factsOk {P : Type} (H : Hier) (F : Facts P) : Bool :=
  let plain := shapedTy { H with iface? := fun _ => none } []
  F.uses.all fun u =>
    u.slot < F.size &&
      match u.fact with
      | .put _ (.of t) | .held t => plain t
      | .flow s => decide (s < F.size)
      | _ => true

end Migrate
