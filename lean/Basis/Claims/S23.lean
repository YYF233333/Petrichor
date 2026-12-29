import Basis.EngineLexical

/- The claims of 02 §2.3 on the name of a lambda. The rest of §2.3 has none yet, so `Basis.lean` does not ask for it whole. -/

namespace Basis
open Lexical

clause "2.3.2a" "a7901323ebbb"
| "**带名 lambda**" : unreasoned "`func down(n): return down.call(n - 1)`. The scope in docs/spec/README.md does not list it, and no project was counted" unlike LambdaNameOutside LambdaNameUnknown
| "形参的默认表达式不算体内" : fact LambdaNameOutside LambdaNameUnknown
| "例如外面有" : fact LambdaNameOutside

end Basis
