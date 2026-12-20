type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
request consume(Node) take [0] { done() }
request wait(Node) { reply(Ticket[int]) }
contract f(bool) -> (int) { ok fault }

f(c: bool) -> (int) {
    scope s {
        case c {
            false() -> op[ask make](1) @L1_1_2
            true() -> values(2)
        }
    }
}
