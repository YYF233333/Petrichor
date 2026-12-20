type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) }
contract f(int) -> (int) { ok fault }

f(k: int) -> (int) {
    let (a0) = op[ask make](1) @L1_1_1 in
    join {
        d(n: Node at a0) = seq(
            op[ask use](n) @L2_1_1,
            return(k)
        )
    } in
    jump d(a0)
}
