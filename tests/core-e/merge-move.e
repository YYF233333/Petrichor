type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request consume(Node) take [0] { done() }
contract f(bool) -> (int) { ok fault }

f(c: bool) -> (int) {
    let (x) = op[ask make](1) @L1_1_1 in
    let (y) = case c {
        false() -> seq(
            op[ask consume](x) @L2_1_1,
            1
        )
        true() -> seq(
            op[ask consume](x) @L3_1_1,
            2
        )
    } in
    return(y)
}
