type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
request find(int) { found(Empty+Node) give [0] }
request use(Node) { used(int) }
contract inloop(int) -> (int) { ok fault }
contract inbranch(bool) -> (int) { ok fault }
contract clear(bool) -> (int) { ok fault }
contract wrap(int) -> (int) { ok fault }

inloop(k: int) -> (int) {
    let (t0) = reserve(Node) in
    join {
        done(t: Empty+Node held at t0, n: int) = return(n)
        loop(t: Empty+Node held at t0, i: int) = case op[ltInt](i, k) @L3_1_9 {
            false() -> jump done(t, i)
            true() -> case op[ltInt](0, i) @L4_1_9 {
                false() -> jump loop(t, op[addInt](i, 1) @L5_1_9)
                true() -> jump loop(replace(t, op[ask find](i) @L6_1_5), op[addInt](i, 1) @L6_1_9)
            }
        }
    } in
    jump loop(t0, 0)
}

inbranch(b: bool) -> (int) {
    scope s {
        let (t0) = reserve(Node) in
        let (c) = op[ask make](1) @L2_1_9 in
        let (t1) = join {
            after(t: Empty+Node held at t0) = values(t)
        } in
        case b {
            false() -> jump after(t0)
            true() -> jump after(replace(t0, op[ask find](2) @L4_1_5))
        } in
        values(7)
    }
}

clear(b: bool) -> (int) {
    scope s {
        let (a0) = op[ask find](1) @L1_1_9 in
        let (c) = op[ask make](2) @L2_1_9 in
        let (a1) = join {
            after(a: Empty+Node held at a0) = values(a)
        } in
        case b {
            false() -> jump after(a0)
            true() -> jump after(replace(a0, reserve(Node)))
        } in
        values(7)
    }
}

wrap(k: int) -> (int) {
    let (t0) = reserve(Node) in
    join {
        loop(t: Empty+Node held at t0, i: int) = case op[ltInt](i, k) @L3_1_9 {
            false() -> return(i)
            true() -> jump loop(replace(t, let (n) = op[ask make](i) @L6_1_5 in
            let (w) = op[Full[Node]](n) @L6_1_3 in
            seq(
                op[ask use](n) @L6_1_7,
                w
            )), op[addInt](i, 1) @L6_1_9)
        }
    } in
    jump loop(t0, 0)
}
