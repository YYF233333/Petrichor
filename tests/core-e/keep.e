type Node = class
request release(Node) take [0] { reply() }
request make(int) { made(Node) give [0] failed(Fault) }
request consume(Node) take [0] { done() }
contract keep(int) -> (int) { ok fault }
release Node = release

keep(k: int) -> (int) {
    let (r) = scope s {
        let (a) = op[ask make](k) @L1_1_2 in
        let (b) = op[ask make](k) @L2_1_2 in
        values(b)
    } in
    seq(
        op[ask consume](r) @L3_1_2,
        values(k)
    )
}
