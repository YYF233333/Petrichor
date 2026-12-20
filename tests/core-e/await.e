type Node = class
request release(Node) take [0] { reply() }
request make(int) { made(Node) give [0] failed(Fault) }
request use(Node) { used(int) failed(Fault) }
request wait(Node) { reply(Ticket[int]) }
contract task(Node, int) -> (int) ctx run take [0] { ok fault stop }
release Node = release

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
