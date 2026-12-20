type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
request wait(Node) { reply(Ticket[int]) }
contract body(Node, int) -> (Node) ctx run final take [0] { ok give [0] fault stop }

body(o: Node, k: int) -> (Node) {
    let (a) = op[ask make](k) @L2_1_2 in
    scope s {
        let (c) = op[ask make](k) @L3_1_2 in
        let (b) = op[ask make](k) @L4_1_2 in
        let (t) = op[ask wait](b) @L5_1_2 in
        let (v) = await(t) @L6_1_2 in
        return(b)
    }
}
