type Node = class
storage child(Node): Node own
request release(Node) take [0] { reply() }
request consume(Node) take [0] { done() }
contract replace(Node, Node) -> (bool) take [0, 1] { ok }
contract clear(Node) -> (bool) { ok }
release Node = release

replace(o: Node, n: Node) -> (bool) {
    scope s {
        let (old) = op[swapIn child](o, n) @L1_1_2 in
        case old {
            Empty() -> values(false)
            Full(x) -> seq(
                op[ask consume](x) @L2_1_2,
                values(true)
            )
        }
    }
}

clear(o: Node) -> (bool) {
    scope s {
        let (old) = op[swapOut child](o) @L3_1_2 in
        values(true)
    }
}
