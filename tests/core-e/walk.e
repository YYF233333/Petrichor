type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
contract walk(Node, int) -> (int) { ok fault }

walk(o: Node, k: int) -> (int) {
    scope outer {
        let (a) = op[ask make](k) @walk#func_1 in
        join {
            again(i: int) = scope body {
                let (t) = op[ask make](i) @walk#func_2 in
                case op[ltInt](i, k) @walk#func_3 {
                    false() -> return(i)
                    true() -> jump again(op[addInt](i, 1) @walk#func_4)
                }
            }
        } in
        jump again(0)
    }
}
