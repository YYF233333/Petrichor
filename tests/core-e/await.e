type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) failed(Fault) fault }
request wait(Node) borrow [0] { reply(Ticket[int]) }
contract task(Node, int) -> (int) ctx run final { ok fault stop }

task(o: Node, k: int) -> (int) {
    scope s1 {
        let (a) = op[ask make](k) @L1_1_2 in
        let (t) = op[ask wait](a) @L2_1_2 in
        let (v) = scope s2 {
            let (b) = op[ask make](k) @L3_1_2 in
            op[addInt](await(t) @L4_1_2, op[ask use](b) @L4_1_3) @L4_1_4
        } in
        values(v)
    }
}
