type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
request consume(Node) take [0] { done() }
contract gone(int) -> (int) { ok fault }

gone(k: int) -> (int) {
    let (a0) = op[ask make](1) @L1_1_9 in
    let (a1) = replace(a0, seq(
        op[ask consume](a0) @L2_1_9,
        op[ask make](2) @L3_1_9
    )) in
    values(k)
}
