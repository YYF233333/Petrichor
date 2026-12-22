type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) }
contract acc(int) -> (int) { ok fault }

acc(k: int) -> (int) {
    scope s {
        let (b) = op[ask make](1) @acc#func_1 in
        let (n) = join {
            loop(x: Node, i: int) = case op[ltInt](i, k) @acc#func_2 {
                false() -> seq(
                    op[ask use](x) @acc#func_3,
                    values(i)
                )
                true() -> jump loop(replace(x, op[ask make](op[addInt](i, 10) @acc#func_4) @acc#func_5), op[addInt](i, 1) @acc#func_6)
            }
        } in
        jump loop(op[ask make](2) @acc#func_7, 0) in
        values(n)
    }
}
