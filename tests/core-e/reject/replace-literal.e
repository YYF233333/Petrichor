type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
contract lit(Node, int) -> (int) take [0] { ok fault }

lit(o: Node, k: int) -> (int) {
    let (x) = 5 in
    let (y) = replace(x, op[ask make](1) @L1_1_9) in
    values(k)
}
