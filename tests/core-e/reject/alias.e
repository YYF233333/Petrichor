type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) }
contract f(int) -> (int) { ok fault }

f(k: int) -> (int) {
    join {
        out(n: Node) = seq(
            op[ask use](n) @f#func_1,
            return(k)
        )
    } in
    scope s {
        let (y) = op[ask make](1) @f#func_2 in
        let (v) = y in
        join {
            d(a: Node at y) = jump out(v)
        } in
        jump d(y)
    }
}
