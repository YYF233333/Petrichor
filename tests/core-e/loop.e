type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) failed(Fault) fault }
contract count(Node, int) -> (int) { ok fault }

count(o: Node, k: int) -> (int) {
    join {
        loop(i: int, acc: int) = case op[ltInt](i, k) @count#func_1 {
            false() -> jump done(acc)
            true() -> scope iter {
                let (t) = op[ask make](i) @count#func_2 in
                let (u) = op[ask use](t) @count#func_3 in
                case op[eqInt](u, 0) @count#func_4 {
                    false() -> jump loop(op[addInt](i, 1) @count#func_5, op[addInt](acc, u) @count#func_6)
                    true() -> jump done(acc)
                }
            }
        }
        done(r: int) = return(r)
    } in
    jump loop(0, 0)
}
