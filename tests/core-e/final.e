type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request wait(Node) borrow [0] { reply(Ticket[int]) }
contract body(Node, int) -> (Node) ctx run final { ok fault stop }

body(o: Node, k: int) -> (Node) {
    let (a) = op[ask make](k) @body#func_1 in
    scope s {
        let (c) = op[ask make](k) @body#func_2 in
        let (b) = op[ask make](k) @body#func_3 in
        let (t) = op[ask wait](b) @body#func_4 in
        let (v) = await(t) @body#func_5 in
        return(b)
    }
}
