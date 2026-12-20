type Node = class
request release(Node) take [0] { reply() }
request make(int) { made(Node) give [0] failed(Fault) }
request use(Node) { used(int) failed(Fault) }
contract pick(bool, int) -> (int) { ok fault }
release Node = release

pick(c: bool, k: int) -> (int) {
    scope s {
        let (n) = case c {
            false() -> op[ask make](k) @L1_1_2
            true() -> scope t {
                let (m) = op[ask make](op[addInt](k, 1) @L2_1_2) @L2_1_3 in
                values(m)
            }
        } in
        op[ask use](n) @L3_1_2
    }
}
