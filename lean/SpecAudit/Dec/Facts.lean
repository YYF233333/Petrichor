import Migrate.Check
import SpecAudit.Dec.Project
import CheckTotal

/-! The premise on facts. -/

namespace SpecAudit.Dec
open Types SpecAudit Migrate

def good (n : Nat) (s : Slot) (f : Fact Slot) : Bool := factsOk G (⟨n, #[⟨s, f, ()⟩]⟩ : Facts Unit)
abbrev puts (t : Ty) : Fact Slot := .put .elem (.of t)

#guard factsOk G (⟨0, #[]⟩ : Facts Unit)
#guard good 1 0 (puts int)
#guard good 1 0 (.put .whole (.of (arr (Pair int str))))
#guard good 1 0 (.put .key .null)
#guard good 1 0 (.put .whole .unknown)
#guard good 1 0 (.put .elem .open_)
#guard good 1 0 (.fresh .dict)
#guard good 1 0 .escapes
#guard good 1 0 (.held (arr (Pair int str)))
#guard good 2 0 (.flow 1)
#guard good 1 0 (.flow 0)
-- No such slot.
#guard !good 1 1 (puts int)
#guard !good 1 1 .escapes
#guard !good 1 0 (.flow 1)
#guard !good 0 0 (.fresh .array)
-- Interfaces, parameters, and types that are not declared.
#guard !good 1 0 (puts I)
#guard !good 1 0 (puts (arr (opt I)))
#guard !good 1 0 (.put .whole (.of (fn [I])))
#guard !good 1 0 (puts tx)
#guard !good 1 0 (puts .void)
#guard !good 1 0 (puts Ghost)
#guard !good 1 0 (.held (arr Ghost))
-- One bad fact among good ones.
#guard !factsOk G (⟨1, #[⟨0, puts int, ()⟩, ⟨0, puts Ghost, ()⟩]⟩ : Facts Unit)

#eval CheckTotal.assertCleanClosure [``Migrate.factsOk] [`Types, `Migrate]

end SpecAudit.Dec
