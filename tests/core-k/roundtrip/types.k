type Item = class
type Box[X] = (f: func(X) -> X, g: (func(X) -> X)?)
type Way = { Plain(func(int) -> int), Named(f: func() -> int, n: int), Maybe((func(int) -> int)?) }
prim a(func(int) -> int?, (func(int) -> int)?) -> int
prim b(func() -> func() -> int?, (func() -> (func() -> int)?)?) -> int
prim c(func(func(int) -> int, func() -> int =, ...func() -> int) -> func() -> int) -> int
prim d((func(int) -> int, func() -> ()), (x: func(int) -> int)) -> int
prim e(Array[func(int) -> int], Array[(func(int) -> int)?]) -> int
prim f(&func(int) -> int, (&func(int) -> int)?, &(func(int) -> int)?) -> int
prim g(Empty+func(int) -> int, (Empty+func(int) -> int)?, Empty+(func(int) -> int)?) -> int
prim h(%X. func(X) -> X, (%X. func(X) -> X)?, %X. (func(X) -> X)?) -> int
