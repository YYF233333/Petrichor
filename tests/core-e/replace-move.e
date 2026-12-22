type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
contract steal(int) -> (int) { ok fault }

steal(k: int) -> (int) {
    let (a0) = op[ask make](1) @steal#func_1 in
    let (b) = op[ask make](2) @steal#func_2 in
    let (a1) = replace(a0, b) in
    values(k)
}
