type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
contract steal(int) -> (int) { ok fault }

steal(k: int) -> (int) {
    let (a0) = op[ask make](1) @L1_1_9 in
    let (b) = op[ask make](2) @L2_1_9 in
    let (a1) = replace(a0, b) in
    values(k)
}
