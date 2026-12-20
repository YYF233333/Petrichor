type Node = class
request release(Node) take [0] { reply() }
request make(int) { made(Node) give [0] failed(Fault) }
request consume(Node) take [0] { done() }
request wait(Node) { reply(Ticket[int]) }
contract f(bool) -> (int) { ok fault }
release Node = release

f(c: bool) -> (int) {
    scope s {
        case c {
            false() -> op[ask make](1) @L1_1_2
            true() -> values(2)
        }
    }
}
