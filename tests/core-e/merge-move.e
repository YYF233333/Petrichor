type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request consume(Node) take [0] { done() }
contract f(bool) -> (int) { ok fault }

f(c: bool) -> (int) {
    let (x) = op[ask make](1) @f#func_1 in
    let (y) = case c {
        false() -> seq(
            op[ask consume](x) @f#func_2,
            1
        )
        true() -> seq(
            op[ask consume](x) @f#func_3,
            2
        )
    } in
    return(y)
}
