import Types.Dec.Layout
import SpecAudit.Dec.Project
import CheckTotal

/-! Acyclic value layout (§3.6.2). -/

namespace SpecAudit.Dec
open Types SpecAudit

#guard !finiteLayout G Loop
#guard !finiteLayout G (opt Loop)
#guard finiteLayout G (arr Loop)
#guard finiteLayout G (.dict str Loop)
#guard finiteLayout G (.task Loop)
#guard !finiteLayout G (.settled Loop)
#guard !finiteLayout G (Pair Loop int)
#guard finiteLayout G (Pair int int)
#guard !finiteLayout G (.result Loop int)
#guard !finiteLayout G (.result int Loop)
#guard !finiteLayout G (.result Loop Loop)
#guard !finiteLayout G (Chain int)
#guard finiteLayout G Dir
#guard finiteLayout G Err
#guard finiteLayout G .void
#guard finiteLayout G tx
#guard finiteLayout G (Pair tx int)
#guard finiteLayout G (.record [1, 2] [int, int])
#guard !finiteLayout G (.record [1, 2] [int, Loop])
#guard finiteLayout G (Wide 0)
#guard finiteLayout G (Held int)
#guard finiteLayout G (Held tx)
#guard !finiteLayout G (Held Loop)
#guard finiteLayout Deep (Long 0 int)
#guard !finiteLayout Deep (Long 0 Loop)

#eval CheckTotal.assertCleanClosure
  [``Types.finiteLayout]
  [`Types]

end SpecAudit.Dec
