type Object = class
type Node = class extends Object
type Task[R] = class
storage live(Object): bool ro shared
storage depth(): int ro
storage cell(Node, int): int shared pre @live(#0) else Gone pre divisorOk(#1) else Zero empty Unset
request rt.fail.Gone(Site) fails Gone { failed(Fault) fault }
request poke(Node, Object) borrow [0, 1] yields pre @live(#0) else Gone pre @live(#1) else Gone { done() }
call direct pre depthOk(@depth()) else Deep
contract f(Node, int) -> (bool) delta 1 { ok fault }
block f ok1 uses [n_0, k_1] facts [@live(n_0), depthOk(@depth())]

f(Node, int) -> (bool) {
start0(n_0: Node, k_1: int):
    a_2: bool = check @live(n_0)
    b_3: bool = check depthOk(@depth())
    c_4: bool = check divisorOk(k_1)
    case a_2 {
        false() -> ok1()
        true() -> ok1()
    }
ok1():
    end ok(c_4)
}
