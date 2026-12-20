type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) }
request find(int) { found(Empty+Node) }
contract f(int) -> (int) { ok fault }

f(k: int) -> (int) {
    let (n) = op[ask make](1) @L1_1_1 in
    let (w) = op[Full[Node]](n) @L2_1_1 in
    let (w2) = replace(w, op[Empty[Node]]() @L2_1_2) in
    seq(
        op[ask use](n) @L3_1_1,
        return(k)
    )
}
