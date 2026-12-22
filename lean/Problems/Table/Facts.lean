import Migrate.Check
import Problems.Table.Project
import CheckTotal

/-! The premise on facts. -/

namespace Problems
open Types SpecAudit Migrate

def good (kinds : List Kind) (s : Slot) (f : Fact) : Bool := factsOk G ⟨kinds.toArray, #[⟨s, f⟩]⟩

#guard factsOk G ⟨#[], #[]⟩
#guard good [.array] 0 (.put .elem int)
#guard good [.array] 0 .escapes
#guard good [.array] 0 .open_
#guard good [.array] 0 (.held (arr (Pair int str)))
#guard good [.array, .array] 0 (.same 1)
#guard good [.dict] 0 (.put .key int)
-- No such slot, a part or a type of the other kind of container.
#guard !good [.array] 1 (.put .elem int)
#guard !good [.array] 1 .escapes
#guard !good [.array] 0 (.same 1)
#guard !good [.array, .dict] 0 (.same 1)
#guard !good [.array] 0 (.put .key int)
#guard !good [.dict] 0 (.put .elem int)
#guard !good [.array] 0 (.held (.dict int int))
#guard !good [.array] 0 (.held bareArr)
#guard !good [.array] 0 (.held int)
-- Interfaces, parameters, and types that are not declared.
#guard !good [.array] 0 (.put .elem I)
#guard !good [.array] 0 (.put .elem (arr (opt I)))
#guard !good [.array] 0 (.put .elem (fn [I]))
#guard !good [.array] 0 (.put .elem tx)
#guard !good [.array] 0 (.put .elem .void)
#guard !good [.array] 0 (.put .elem Ghost)
#guard !good [.array] 0 (.held (arr Ghost))

#eval CheckTotal.assertCleanClosure [``Migrate.factsOk] [`Types, `Migrate]

end Problems
