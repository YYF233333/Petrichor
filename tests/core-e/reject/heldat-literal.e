type Node = class
request release(Node) take [0] releases { reply() }
contract lit(Node, int) -> (int) { ok fault }

lit(o: Node, k: int) -> (int) {
    let (y) = 5 in
    join {
        d(a: Node at y, n: int) = return(n)
    } in
    jump d(o, k)
}
