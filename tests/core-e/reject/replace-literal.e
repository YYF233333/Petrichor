type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
contract lit(Node, int) -> (int) { ok fault }

lit(o: Node, k: int) -> (int) {
    let (x) = 5 in
    let (y) = replace(x, op[ask make](1) @lit#func_1) in
    values(k)
}
