type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) }
request find(int) { found(Empty+Node) }
contract f(int) -> (int) { ok fault }

f(k: int) -> (int) {
    let (n) = op[ask make](1) @f#func_1 in
    let (w) = op[Full[Node]](n) @f#func_2 in
    let (w2) = replace(w, op[Empty[Node]]() @f#func_3) in
    seq(
        op[ask use](n) @f#func_4,
        return(k)
    )
}
