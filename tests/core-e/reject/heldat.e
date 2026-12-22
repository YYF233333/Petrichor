type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) failed(Fault) fault }
contract stale(int) -> (int) { ok fault }

stale(k: int) -> (int) {
    let (a0) = op[ask make](1) @stale#func_1 in
    let (n) = join {
        loop(a: Node at a0, i: int) = case op[ltInt](i, k) @stale#func_2 {
            false() -> values(i)
            true() -> jump loop(replace(a, op[ask make](i) @stale#func_3), op[addInt](i, 1) @stale#func_4)
        }
    } in
    jump loop(a0, 0) in
    op[ask use](a0) @stale#func_5
}
