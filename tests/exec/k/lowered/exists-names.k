type script.A∃B = class
storage member.script.A∃B.n(script.A∃B): int empty SlotEmpty
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request release(script.A∃B) take [0] releases { reply() }
request 取(int) { 拿到(script.A∃B) }
contract script.A∃B.f(script.A∃B, int) -> (int) { ok fault }
block script.A∃B.f 拿到1 uses [self_0_0, ∃n_3_1]
block script.A∃B.f got2 uses [self_0_0, ∃n_3_1, z_3]
block script.A∃B.f rel3 uses [self_0_0, ∃n_3_1, z_5]
block script.A∃B.f rel4 uses [∃n_3_1]
block script.A∃B.f bad5 uses [self_0_0, ∃n_3_1, z_3]
block script.A∃B.f failed6 uses [self_0_0, z_3]
block script.A∃B.f rel7 uses [self_0_0, z_7]
block script.A∃B.f rel8 uses [z_7]

script.A∃B.f(script.A∃B, int) -> (int) {
start0(self_0_0: script.A∃B, ∃n_3_1: int):
    ask 取(∃n_3_1) @f#func_1 {
        拿到(y_2) -> 拿到1(y_2)
    }
拿到1(z_3: script.A∃B):
    t_4: Empty+int = load member.script.A∃B.n(self_0_0)
    case t_4 {
        Empty() -> bad5()
        Full(o_8) -> got2(o_8)
    }
got2(z_5: int):
    ask release(z_3) @ℓ {
        reply() -> rel3()
    }
rel3():
    ask release(self_0_0) @ℓ {
        reply() -> rel4()
    }
rel4():
    end ok(∃n_3_1)
bad5():
    ask rt.fail.SlotEmpty(f#func_2) @f#func_2 {
        failed(y_6) -> failed6(y_6)
    }
failed6(z_7: Fault):
    ask release(z_3) @ℓ {
        reply() -> rel7()
    }
rel7():
    ask release(self_0_0) @ℓ {
        reply() -> rel8()
    }
rel8():
    end fault(z_7)
}
