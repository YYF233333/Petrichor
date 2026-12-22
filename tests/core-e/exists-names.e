type script.A∃B = class
storage member.script.A∃B.n(script.A∃B): int empty SlotEmpty
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request release(script.A∃B) take [0] releases { reply() }
request 取(int) { 拿到(script.A∃B) }
contract script.A∃B.f(script.A∃B, int) -> (int) { ok fault }

script.A∃B.f(self_0: script.A∃B, ∃n_3: int) -> (int) {
    scope s {
        let (a∃b_4) = op[ask 取](∃n_3) @f#func_1 in
        let (m_5) = op[load member.script.A∃B.n](self_0) @f#func_2 in
        values(∃n_3)
    }
}
