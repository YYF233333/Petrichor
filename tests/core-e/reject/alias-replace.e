type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) }
contract f(int) -> (int) { ok fault }

f(k: int) -> (int) {
    let (a0) = op[ask make](1) @f#func_1 in
    let (v) = a0 in
    let (a1) = replace(a0, op[ask make](2) @f#func_2) in
    op[ask use](v) @f#func_3
}
