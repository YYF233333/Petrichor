type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request find(int) { found(Empty+Node) }
request use(Node) borrow [0] { used(int) }
contract inloop(int) -> (int) { ok fault }
contract inbranch(bool) -> (int) { ok fault }
contract clear(bool) -> (int) { ok fault }
contract wrap(int) -> (int) { ok fault }

inloop(k: int) -> (int) {
    let (t0) = op[Empty[Node]]() @inloop#func_1 in
    join {
        done(t: Empty+Node at t0, n: int) = return(n)
        loop(t: Empty+Node at t0, i: int) = case op[ltInt](i, k) @inloop#func_2 {
            false() -> jump done(t, i)
            true() -> case op[ltInt](0, i) @inloop#func_3 {
                false() -> jump loop(t, op[addInt](i, 1) @inloop#func_4)
                true() -> jump loop(replace(t, op[ask find](i) @inloop#func_5), op[addInt](i, 1) @inloop#func_6)
            }
        }
    } in
    jump loop(t0, 0)
}

inbranch(b: bool) -> (int) {
    scope s {
        let (t0) = op[Empty[Node]]() @inbranch#func_1 in
        let (c) = op[ask make](1) @inbranch#func_2 in
        let (t1) = join {
            after(t: Empty+Node at t0) = values(t)
        } in
        case b {
            false() -> jump after(t0)
            true() -> jump after(replace(t0, op[ask find](2) @inbranch#func_3))
        } in
        values(7)
    }
}

clear(b: bool) -> (int) {
    scope s {
        let (a0) = op[ask find](1) @clear#func_1 in
        let (c) = op[ask make](2) @clear#func_2 in
        let (a1) = join {
            after(a: Empty+Node at a0) = values(a)
        } in
        case b {
            false() -> jump after(a0)
            true() -> jump after(replace(a0, op[Empty[Node]]() @clear#func_3))
        } in
        values(7)
    }
}

wrap(k: int) -> (int) {
    let (t0) = op[Empty[Node]]() @wrap#func_1 in
    join {
        loop(t: Empty+Node at t0, i: int) = case op[ltInt](i, k) @wrap#func_2 {
            false() -> return(i)
            true() -> jump loop(replace(t, let (n) = op[ask make](i) @wrap#func_3 in
            seq(
                op[ask use](n) @wrap#func_4,
                op[Full[Node]](n) @wrap#func_5
            )), op[addInt](i, 1) @wrap#func_6)
        }
    } in
    jump loop(t0, 0)
}
