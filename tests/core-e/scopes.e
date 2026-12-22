type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) failed(Fault) fault }
contract nest(Node, int, Fault) -> (int) { ok fault }

nest(o: Node, k: int, f: Fault) -> (int) {
    scope outer {
        let (a) = op[ask make](k) @nest#func_1 in
        let (n) = scope inner {
            let (b) = op[ask make](op[addInt](k, 1) @nest#func_2) @nest#func_3 in
            case op[ltInt](k, 0) @nest#func_4 {
                false() -> op[ask use](b) @nest#func_5
                true() -> return(k)
            }
        } in
        case op[eqInt](n, 0) @nest#func_6 {
            false() -> op[ask use](a) @nest#func_7
            true() -> fail @nest#func_8 (f)
        }
    }
}
