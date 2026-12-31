import Meaning.Verify
import SpecAudit.Builtins

namespace SpecAudit.Operators
open Types Meaning SpecAudit.Builtins

#guard [.bitAnd, .bitOr, .bitXor, .shiftLeft, .shiftRight].all fun op => pairs.all fun p =>
  row H op (.builtin p.1) (.builtin p.2) == if p == (.int, .int) then some (.builtin .int, .builtin .int, .builtin .int) else none

end SpecAudit.Operators
