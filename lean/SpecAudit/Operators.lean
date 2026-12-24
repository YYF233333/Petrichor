import Meaning.Verify
import SpecAudit.Conversions

/-
03 §3.5.1 item c, worked out for each two of the engine's own types: which operands an operator on bits takes, what they become and what
it gives. The programs of tests/cases do not show an operand too many: no float goes to an `int`, so such a program gets no answer and is
not accepted.
-/

namespace SpecAudit.Operators
open Types Basis Meaning

#guard [.bitAnd, .bitOr, .bitXor, .shiftLeft, .shiftRight].all fun op => pairs.all fun p =>
  row Conversions.H op (.builtin p.1) (.builtin p.2) == if p == (.int, .int) then some (.builtin .int, .builtin .int, .builtin .int) else none

end SpecAudit.Operators
