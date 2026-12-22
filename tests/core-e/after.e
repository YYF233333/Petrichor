type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) }
contract after(int) -> (int) { ok fault }
contract drop(int) -> (int) { ok fault }

after(k: int) -> (int) {
    scope s {
        let (a0) = op[ask make](1) @after#func_1 in
        let (b) = op[ask make](2) @after#func_2 in
        let (a2, n) = join {
            done(a: Node at a0, i: int) = values(a, i)
            loop(a: Node at a0, i: int) = case op[ltInt](i, k) @after#func_3 {
                false() -> jump done(a, i)
                true() -> jump loop(replace(a, op[ask make](op[addInt](i, 10) @after#func_4) @after#func_5), op[addInt](i, 1) @after#func_6)
            }
        } in
        jump loop(a0, 0) in
        op[ask use](a2) @after#func_7
    }
}

drop(k: int) -> (int) {
    scope s {
        let (a0) = op[ask make](1) @drop#func_1 in
        let (b) = op[ask make](2) @drop#func_2 in
        let (n) = join {
            done(a: Node at a0, i: int) = values(i)
            loop(a: Node at a0, i: int) = case op[ltInt](i, k) @drop#func_3 {
                false() -> jump done(a, i)
                true() -> jump loop(replace(a, op[ask make](op[addInt](i, 10) @drop#func_4) @drop#func_5), op[addInt](i, 1) @drop#func_6)
            }
        } in
        jump loop(a0, 0) in
        values(n)
    }
}
