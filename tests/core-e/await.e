type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) failed(Fault) fault }
request wait(Node) borrow [0] { reply(Ticket[int]) }
contract task(Node, int) -> (int) ctx run final { ok fault stop }

task(o: Node, k: int) -> (int) {
    scope s1 {
        let (a) = op[ask make](k) @task#func_1 in
        let (t) = op[ask wait](a) @task#func_2 in
        let (v) = scope s2 {
            let (b) = op[ask make](k) @task#func_3 in
            op[addInt](await(t) @task#func_4, op[ask use](b) @task#func_5) @task#func_6
        } in
        values(v)
    }
}
