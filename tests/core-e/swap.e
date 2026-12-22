type Node = class
storage child(Node): Node
request release(Node) take [0] releases { reply() }
request consume(Node) take [0] { done() }
contract replace(Node, Node) -> (bool) { ok }
contract clear(&Node) -> (bool) { ok }

replace(o: Node, n: Node) -> (bool) {
    scope s {
        let (old) = op[swapIn child](o, n) @replace#func_1 in
        case old {
            Empty() -> values(false)
            Full(x) -> seq(
                op[ask consume](x) @replace#func_2,
                values(true)
            )
        }
    }
}

clear(o: &Node) -> (bool) {
    scope s {
        let (old) = op[swapOut child](o) @clear#func_1 in
        values(true)
    }
}
