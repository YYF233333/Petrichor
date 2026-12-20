type Node = class
request release(Node) take [0] releases { reply() }
contract f(Node) -> (Node) { ok }

f(x: Node) -> (Node) {
    join {
        d(u: Node at x, v: Node at x) = seq(
            op[Full[Node]](v) @L1_1_1,
            return(u)
        )
    } in
    jump d(x, x)
}
