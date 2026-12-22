type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) }
contract looped(int) -> (int) { ok fault }
contract branched(bool) -> (int) { ok fault }

looped(k: int) -> (int) {
    scope s {
        let (x0) = op[Empty[Node]]() @looped#func_1 in
        let (b) = op[ask make](100) @looped#func_2 in
        join {
            loop(x: Empty+Node at x0, i: int) = case op[ltInt](i, k) @looped#func_3 {
                false() -> values(i)
                true() -> let (x1) = replace(x, op[ask make](i) @looped#func_4) in
                seq(
                    op[ask use](x1) @looped#func_5,
                    jump loop(op[Full[Node]](x1) @looped#func_6, op[addInt](i, 1) @looped#func_7)
                )
            }
        } in
        jump loop(x0, 0)
    }
}

branched(b: bool) -> (int) {
    let (x0) = op[Empty[Node]]() @branched#func_1 in
    let (c) = op[ask make](1) @branched#func_2 in
    join {
        after(x: Empty+Node at x0) = case x {
            Empty() -> return(0)
            Full(o) -> return(op[ask use](o) @branched#func_4)
        }
    } in
    case b {
        false() -> jump after(x0)
        true() -> let (x1) = replace(x0, op[ask make](2) @branched#func_3) in
        jump after(op[Full[Node]](x1) @branched#func_3)
    }
}
