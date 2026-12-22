type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) failed(Fault) fault }
contract stale(int) -> (int) { ok fault }

stale(k: int) -> (int) {
    let (a0) = op[ask make](1) @stale#func_1 in
    let (a1) = replace(a0, op[ask make](3) @stale#func_2) in
    op[ask use](a0) @stale#func_3
}
