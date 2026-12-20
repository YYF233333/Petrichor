type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
request use(Node) { used(int) }
contract f(int) -> (int) { ok fault }

f(k: int) -> (int) {
    join {
        out(n: Node) = seq(
            op[ask use](n) @L2_1_9,
            return(k)
        )
    } in
    scope s {
        let (y) = op[ask make](1) @L4_1_9 in
        let (v) = y in
        join {
            d(a: Node held at y) = jump out(v)
        } in
        jump d(y)
    }
}
