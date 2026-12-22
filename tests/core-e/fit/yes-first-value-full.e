type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) }
contract f(int) -> (int) { ok fault }

f(k: int) -> (int) {
    let (x_0) = op[Empty[Node]]() @f#func_1 in
    let (x_1) = replace(x_0, op[Full[Node]](op[ask make](1) @f#func_1) @f#func_1) in
    return(case op[borrow](x_1) @f#func_1 {
        Empty() -> 0
        Full(p) -> op[ask use](p) @f#func_1
    })
}
