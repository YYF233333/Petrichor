type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request consume(Node) take [0] { done() }
request wait(Node) borrow [0] { reply(Ticket[int]) }
contract f(Node) -> (int) { ok }

f(o: Node) -> (int) {
    seq(
        op[ask consume](o) @f#func_1,
        seq(
            op[ask consume](o) @f#func_2,
            values(0)
        )
    )
}
