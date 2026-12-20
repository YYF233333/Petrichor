type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
request use(Node) { used(int) }
contract acc(int) -> (int) { ok fault }

acc(k: int) -> (int) {
    scope s {
        let (b) = op[ask make](1) @L1_1_9 in
        let (n) = join {
            loop(x: Node held, i: int) = case op[ltInt](i, k) @L3_1_9 {
                false() -> seq(
                    op[ask use](x) @L4_1_9,
                    values(i)
                )
                true() -> jump loop(replace(x, op[ask make](op[addInt](i, 10) @L5_1_9) @L5_1_5), op[addInt](i, 1) @L5_1_7)
            }
        } in
        jump loop(op[ask make](2) @L6_1_9, 0) in
        values(n)
    }
}
