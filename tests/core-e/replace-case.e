type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) }
request consume(Node) take [0] { done() }
request find(int) { found(Empty+Node) }
contract f(int) -> (int) { ok fault }

f(k: int) -> (int) {
    let (a0) = op[Empty[Node]]() @L1_1_1 in
    let (b) = op[ask find](2) @L2_1_1 in
    let (a1) = replace(a0, case b {
        Empty() -> op[Empty[Node]]() @L3_1_1
        Full(o) -> op[Full[Node]](o) @L3_1_2
    }) in
    return(k)
}
