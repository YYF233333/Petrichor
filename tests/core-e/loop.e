type Node = class
request release(Node) take [0] { reply() }
request make(int) { made(Node) give [0] failed(Fault) }
request use(Node) { used(int) failed(Fault) }
contract count(Node, int) -> (int) take [0] { ok fault }
release Node = release

count(o: Node, k: int) -> (int) {
    join {
        loop(i: int, acc: int) = case op[ltInt](i, k) @L1_1_2 {
            false() -> jump done(acc)
            true() -> scope iter {
                let (t) = op[ask make](i) @L2_1_2 in
                let (u) = op[ask use](t) @L3_1_2 in
                case op[eqInt](u, 0) @L4_1_2 {
                    false() -> jump loop(op[addInt](i, 1) @L5_1_2, op[addInt](acc, u) @L5_1_3)
                    true() -> jump done(acc)
                }
            }
        }
        done(r: int) = return(r)
    } in
    jump loop(0, 0)
}
