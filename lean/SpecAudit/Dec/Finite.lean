import Types.Dec.Finite
import SpecAudit.Dec.Project
import CheckTotal

/-! Finite values (03:314-315). -/

namespace SpecAudit.Dec
open Types SpecAudit

def none_ : TypeParamId → Bool := fun _ => false
def all_ : TypeParamId → Bool := fun _ => true

#guard !finite G none_ Loop
#guard finite G none_ (opt Loop)
#guard finite G none_ (arr Loop)
#guard finite G none_ (.task Loop)
#guard !finite G none_ (Pair Loop int)
#guard finite G none_ (Pair int int)
#guard finite G none_ (.result Loop int)
#guard finite G none_ (.result int Loop)
#guard !finite G none_ (.result Loop Loop)
#guard finite G none_ (Chain Loop)
#guard finite G none_ Dir
#guard finite G none_ Err
#guard !finite G none_ .void
#guard !finite G none_ tx
#guard finite G all_ tx
#guard finite G all_ (Pair tx int)
#guard !finite G none_ (Pair tx int)
#guard finite G none_ (.record [1, 2] [int, int])
#guard !finite G none_ (.record [1, 2] [int, Loop])
#guard finite G none_ (Wide 0)

#guard finite Deep none_ (Long 0 int)
#guard !finite Deep none_ (Long 0 Loop)

#eval CheckTotal.assertCleanClosure
  [``Types.finite]
  [`Types]

end SpecAudit.Dec
