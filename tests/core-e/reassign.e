type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) }
contract three(int) -> (int) { ok fault }
contract later(int) -> (int) { ok fault }
contract body(int) -> (int) ctx run final { ok fault stop }

three(k: int) -> (int) {
    scope s {
        let (a0) = op[ask make](1) @three#func_1 in
        let (b) = op[ask make](2) @three#func_2 in
        let (a1) = replace(a0, op[ask make](3) @three#func_3) in
        values(k)
    }
}

later(k: int) -> (int) {
    scope s {
        let (a0) = op[Empty[Node]]() @later#func_1 in
        let (b) = op[ask make](2) @later#func_2 in
        let (a1) = replace(a0, op[ask make](3) @later#func_3) in
        op[ask use](a1) @later#func_4
    }
}

body(k: int) -> (int) {
    let (a0) = op[ask make](1) @body#func_1 in
    let (b) = op[ask make](2) @body#func_2 in
    let (a1) = replace(a0, op[ask make](3) @body#func_3) in
    return(k)
}
