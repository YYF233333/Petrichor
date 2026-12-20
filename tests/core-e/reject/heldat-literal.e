type Node = class
request release(Node) take [0] releases { reply() }
contract lit(Node, int) -> (int) take [0] { ok fault }

lit(o: Node, k: int) -> (int) {
    let (y) = 5 in
    join {
        d(a: Node held at y, n: int) = return(n)
    } in
    jump d(o, k)
}
