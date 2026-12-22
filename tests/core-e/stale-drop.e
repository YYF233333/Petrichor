type Node = class
request release(Node) take [0] releases { reply() }
request poke(Node) borrow [0] { done() }
contract f(Node) -> () { ok }

f(x: Node) -> () {
    seq(
        values(x, let (y) = op[Full[Node]](x) @f#func_1 in
        join {
            d() = 1
        } in
        jump d()),
        values()
    )
}
