type Node = class
request release(Node) take [0] { reply() }
request make(int) { made(Node) give [0] failed(Fault) }
request use(Node) { used(int) failed(Fault) }
contract nest(Node, int, Fault) -> (int) take [0] { ok fault }
release Node = release

nest(o: Node, k: int, f: Fault) -> (int) {
    scope outer {
        let (a) = op[ask make](k) @L1_1_2 in
        let (n) = scope inner {
            let (b) = op[ask make](op[addInt](k, 1) @L2_1_2) @L2_1_3 in
            case op[ltInt](k, 0) @L3_1_2 {
                false() -> op[ask use](b) @L4_1_2
                true() -> return(k)
            }
        } in
        case op[eqInt](n, 0) @L5_1_2 {
            false() -> op[ask use](a) @L6_1_2
            true() -> fail @L7_1_2 (f)
        }
    }
}
