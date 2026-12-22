type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) failed(Fault) fault }
contract pick(bool, int) -> (int) { ok fault }

pick(c: bool, k: int) -> (int) {
    scope s {
        let (n) = case c {
            false() -> op[ask make](k) @pick#func_1
            true() -> scope t {
                let (m) = op[ask make](op[addInt](k, 1) @pick#func_2) @pick#func_3 in
                values(m)
            }
        } in
        op[ask use](n) @pick#func_4
    }
}
