type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
contract clear(int) -> (int) { ok fault }

clear(k: int) -> (int) {
    let (a0) = op[ask make](k) @clear#func_1 in
    let (a1) = replace(a0, op[Empty[Node]]() @clear#func_2) in
    return(k)
}
