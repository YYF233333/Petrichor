type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request consume(Node) take [0] { done() }
contract keep(int) -> (int) { ok fault }

keep(k: int) -> (int) {
    let (r) = scope s {
        let (a) = op[ask make](k) @keep#func_1 in
        let (b) = op[ask make](k) @keep#func_2 in
        values(b)
    } in
    seq(
        op[ask consume](r) @keep#func_3,
        values(k)
    )
}
