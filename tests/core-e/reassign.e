type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
contract three(int) -> (int) { ok fault }
contract later(int) -> (int) { ok fault }
contract body(int) -> (int) ctx run final { ok fault stop }

three(k: int) -> (int) {
    scope s {
        let (a0) = op[ask make](1) @L1_1_9 in
        let (b) = op[ask make](2) @L2_1_9 in
        let (a1) = replace(a0, op[ask make](3) @L3_1_5) in
        values(k)
    }
}

later(k: int) -> (int) {
    scope s {
        let (a0) = op[Empty[Node]]() @L9_1_0 in
        let (b) = op[ask make](2) @L2_1_9 in
        let (a1) = replace(a0, op[ask make](3) @L3_1_5) in
        values(k)
    }
}

body(k: int) -> (int) {
    let (a0) = op[ask make](1) @L1_1_9 in
    let (b) = op[ask make](2) @L2_1_9 in
    let (a1) = replace(a0, op[ask make](3) @L3_1_5) in
    return(k)
}
