type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request consume(Node) take [0] { done() }
request wait(Node) borrow [0] { reply(Ticket[int]) }
contract f(bool) -> (int) { ok fault }

f(c: bool) -> (int) {
    scope s {
        case c {
            false() -> op[ask make](1) @f#func_1
            true() -> values(2)
        }
    }
}
