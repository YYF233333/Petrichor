type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request consume(Node) take [0] { done() }
contract gone(int) -> (int) { ok fault }

gone(k: int) -> (int) {
    let (a0) = op[ask make](1) @gone#func_1 in
    let (a1) = replace(a0, seq(
        op[ask consume](a0) @gone#func_2,
        op[ask make](2) @gone#func_3
    )) in
    values(k)
}
