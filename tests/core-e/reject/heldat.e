type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
request use(Node) { used(int) failed(Fault) fault }
contract stale(int) -> (int) { ok fault }

stale(k: int) -> (int) {
    let (a0) = op[ask make](1) @L1_1_9 in
    let (n) = join {
        loop(a: Node held at a0, i: int) = case op[ltInt](i, k) @L3_1_9 {
            false() -> values(i)
            true() -> jump loop(replace(a, op[ask make](i) @L4_1_5), op[addInt](i, 1) @L4_1_9)
        }
    } in
    jump loop(a0, 0) in
    op[ask use](a0) @L7_1_9
}
