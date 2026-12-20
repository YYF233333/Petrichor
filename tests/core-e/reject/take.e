type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
request consume(Node) take [0] { done() }
request wait(Node) { reply(Ticket[int]) }
contract f(Node) -> (int) take [0] { ok }

f(o: Node) -> (int) {
    seq(
        op[ask consume](o) @L1_1_2,
        seq(
            op[ask consume](o) @L1_1_3,
            values(0)
        )
    )
}
