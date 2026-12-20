type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
request use(Node) { used(int) }
contract after(int) -> (int) { ok fault }
contract drop(int) -> (int) { ok fault }

after(k: int) -> (int) {
    scope s {
        let (a0) = op[ask make](1) @L1_1_9 in
        let (b) = op[ask make](2) @L2_1_9 in
        let (a2, n) = join {
            done(a: Node held at a0, i: int) = values(a, i)
            loop(a: Node held at a0, i: int) = case op[ltInt](i, k) @L4_1_9 {
                false() -> jump done(a, i)
                true() -> jump loop(replace(a, op[ask make](op[addInt](i, 10) @L5_1_9) @L5_1_5), op[addInt](i, 1) @L6_1_9)
            }
        } in
        jump loop(a0, 0) in
        op[ask use](a2) @L8_1_9
    }
}

drop(k: int) -> (int) {
    scope s {
        let (a0) = op[ask make](1) @L1_1_9 in
        let (b) = op[ask make](2) @L2_1_9 in
        let (n) = join {
            done(a: Node held at a0, i: int) = values(i)
            loop(a: Node held at a0, i: int) = case op[ltInt](i, k) @L4_1_9 {
                false() -> jump done(a, i)
                true() -> jump loop(replace(a, op[ask make](op[addInt](i, 10) @L5_1_9) @L5_1_5), op[addInt](i, 1) @L6_1_9)
            }
        } in
        jump loop(a0, 0) in
        values(n)
    }
}
