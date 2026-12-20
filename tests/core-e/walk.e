type Node = class
request release(Node) take [0] { reply() }
request make(int) { made(Node) give [0] failed(Fault) }
contract walk(Node, int) -> (int) take [0] { ok fault }
release Node = release

walk(o: Node, k: int) -> (int) {
    scope outer {
        let (a) = op[ask make](k) @L1_1_2 in
        join {
            again(i: int) = scope body {
                let (t) = op[ask make](i) @L2_1_2 in
                case op[ltInt](i, k) @L3_1_2 {
                    false() -> return(i)
                    true() -> jump again(op[addInt](i, 1) @L4_1_2)
                }
            }
        } in
        jump again(0)
    }
}
