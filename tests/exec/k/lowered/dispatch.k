type Task[R] = class
type Object = class
type Node = class extends Object
type script.Shared.Damageable = interface
type script.A.Enemy = class extends Node bound implements [script.Shared.Damageable]
storage member.script.A.Enemy.hp(script.A.Enemy): int shared pre @rt.binding_live.script.A.Enemy(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Shared.Damageable(script.Shared.Damageable): bool ro shared empty BindingTerminated
storage rt.binding_live.script.A.Enemy(script.A.Enemy): bool ro shared empty BindingTerminated
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request value.drop[script.Shared.Damageable](script.Shared.Damageable) take [0] yields releases { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Shared.Damageable.self.hit(Ctx, Unowned[script.Shared.Damageable], { A0(), A1(int) }) -> (int) ctx sync slot delta 1 pre @rt.binding_live.script.Shared.Damageable(#1) else BindingTerminated { ok fault }
contract script.A.Enemy.func.hit(Ctx, script.A.Enemy, { A0(), A1(int), A2(int, bool) }) -> (int) ctx sync delta 1 { ok fault }
contract script.A.Enemy.as.Shared.Damageable.self.hit(Ctx, script.A.Enemy, { A0(), A1(int) }) -> (int) ctx sync delta 0 { ok fault }
contract script.A.func.strike(Ctx, script.Shared.Damageable) -> (int) ctx sync delta 1 { ok fault }
impl script.A.Enemy: script.Shared.Damageable.self.hit = script.A.Enemy.as.Shared.Damageable.self.hit
block script.A.Enemy.func.hit out1 uses [ctx_0, self_1, args_2]
block script.A.Enemy.func.hit A02 uses [ctx_0, self_1, args_2]
block script.A.Enemy.func.hit A13 uses [ctx_0, self_1, args_2]
block script.A.Enemy.func.hit A24 uses [ctx_0, self_1, args_2]
block script.A.Enemy.func.hit out5 uses [ctx_0, self_1, args_2, r_9, r_10]
block script.A.Enemy.func.hit true6 uses [ctx_0, self_1, args_2, r_9, r_10]
block script.A.Enemy.func.hit false7 uses [ctx_0, self_1, args_2, r_9, r_10]
block script.A.Enemy.func.hit got8 uses [ctx_0, self_1, args_2, r_9, r_10, t_12]
block script.A.Enemy.func.hit got9 uses [ctx_0, self_1, args_2, r_9, r_10, t_12]
block script.A.Enemy.func.hit bad10 uses [ctx_0, self_1, args_2, r_9, r_10, t_12]
block script.A.Enemy.func.hit bad12 uses [ctx_0, self_1, args_2, r_9, r_10, t_12]
block script.A.Enemy.func.hit ok14 uses [ctx_0, self_1, args_2, r_9, r_10, t_12] facts [@rt.binding_live.script.A.Enemy(self_1)]
block script.A.Enemy.func.hit bad15 uses [ctx_0, self_1, args_2, r_9, r_10, t_12, t_15]
block script.A.Enemy.func.hit ok17 uses [ctx_0, self_1, args_2, r_9, r_10, t_12, t_15] facts [@rt.binding_live.script.A.Enemy(self_1)]
block script.A.Enemy.func.hit bad18 uses [ctx_0, self_1, args_2, r_9, r_10, t_12]
block script.A.Enemy.func.hit bad20 uses [ctx_0, self_1, args_2, r_9, r_10, t_12]
block script.A.Enemy.func.hit ok22 uses [ctx_0, self_1, args_2, r_9, r_10, t_12] facts [@rt.binding_live.script.A.Enemy(self_1)]
block script.A.Enemy.as.Shared.Damageable.self.hit out1 uses [ctx_0, self_1, args_2]
block script.A.Enemy.as.Shared.Damageable.self.hit A02 uses [ctx_0, self_1, args_2]
block script.A.Enemy.as.Shared.Damageable.self.hit A13 uses [ctx_0, self_1, args_2]
block script.A.Enemy.as.Shared.Damageable.self.hit ok4 uses [ctx_0, self_1, args_2, r_7]
block script.A.Enemy.as.Shared.Damageable.self.hit bad6 uses [ctx_0, self_1, args_2, r_7]
block script.A.Enemy.as.Shared.Damageable.self.hit ok8 uses [ctx_0, self_1, args_2, r_7] facts [depthOk(@rt.depth())]
block script.A.func.strike ok1 uses [ctx_0, d_1]
block script.A.func.strike ok2 uses [ctx_0, d_1, z_5]
block script.A.func.strike rel3 uses [t_10]
block script.A.func.strike fault4 uses [d_1]
block script.A.func.strike rel5 uses [z_12]
block script.A.func.strike bad6 uses [ctx_0, d_1, z_5, t_6, t_7]
block script.A.func.strike failed7 uses [d_1]
block script.A.func.strike rel8 uses [z_14]
block script.A.func.strike bad9 uses [ctx_0, d_1, z_5, t_6, t_7]
block script.A.func.strike failed10 uses [d_1]
block script.A.func.strike rel11 uses [z_16]
block script.A.func.strike ok12 uses [ctx_0, d_1, z_5, t_6, t_7] facts [@rt.binding_live.script.Shared.Damageable(t_6)]
block script.A.func.strike ok13 uses [ctx_0, d_1, z_5, t_6, t_7] facts [@rt.binding_live.script.Shared.Damageable(t_6), depthOk(@rt.depth())]
block script.A.func.strike fault14 uses [d_1]
block script.A.func.strike rel15 uses [z_20]
block script.A.func.strike bad16 uses [ctx_0, d_1, t_2, t_3]
block script.A.func.strike failed17 uses [d_1]
block script.A.func.strike rel18 uses [z_22]
block script.A.func.strike bad19 uses [ctx_0, d_1, t_2, t_3]
block script.A.func.strike failed20 uses [d_1]
block script.A.func.strike rel21 uses [z_24]
block script.A.func.strike ok22 uses [ctx_0, d_1, t_2, t_3] facts [@rt.binding_live.script.Shared.Damageable(t_2)]
block script.A.func.strike ok23 uses [ctx_0, d_1, t_2, t_3] facts [@rt.binding_live.script.Shared.Damageable(t_2), depthOk(@rt.depth())]

script.A.Enemy.func.hit(Ctx, script.A.Enemy, { A0(), A1(int), A2(int, bool) }) -> (int) {
start0(ctx_0: Ctx, self_1: script.A.Enemy, args_2: { A0(), A1(int), A2(int, bool) }):
    case args_2 {
        A0() -> A02()
        A1(c_4) -> A13(c_4)
        A2(c_7, c_8) -> A24(c_7, c_8)
    }
out1(r_9: int, r_10: bool):
    case r_10 {
        true() -> true6()
        false() -> false7()
    }
A02():
    jump out1(1, false)
A13(z_3: int):
    jump out1(z_3, false)
A24(z_5: int, z_6: bool):
    jump out1(z_5, z_6)
out5(r_11: int):
    t_12: int = pure mulInt(r_9, r_11)
    ok_33: bool = check @rt.binding_live.script.A.Enemy(self_1)
    case ok_33 {
        false() -> bad20()
        true() -> ok22()
    }
true6():
    jump out5(2)
false7():
    jump out5(1)
got8(z_14: int):
    t_15: int = pure subInt(z_14, t_12)
    ok_27: bool = check @rt.binding_live.script.A.Enemy(self_1)
    case ok_27 {
        false() -> bad15()
        true() -> ok17()
    }
got9(z_18: int):
    end ok(z_18)
bad10():
    ask rt.fail.SlotEmpty(Enemy.hit#func_11) @Enemy.hit#func_11 {
        failed(y_19) -> failed11(y_19)
    }
failed11(z_20: Fault):
    end fault(z_20)
bad12():
    ask rt.fail.BindingTerminated(Enemy.hit#func_11) @Enemy.hit#func_11 {
        failed(y_22) -> failed13(y_22)
    }
failed13(z_23: Fault):
    end fault(z_23)
ok14():
    t_17: Empty+int = load member.script.A.Enemy.hp(self_1)
    case t_17 {
        Empty() -> bad10()
        Full(o_21) -> got9(o_21)
    }
bad15():
    ask rt.fail.BindingTerminated(Enemy.hit#func_1) @Enemy.hit#func_1 {
        failed(y_25) -> failed16(y_25)
    }
failed16(z_26: Fault):
    end fault(z_26)
ok17():
    old_16: Empty+int = swap member.script.A.Enemy.hp(self_1, Full(t_15))
    ok_24: bool = check @rt.binding_live.script.A.Enemy(self_1)
    case ok_24 {
        false() -> bad12()
        true() -> ok14()
    }
bad18():
    ask rt.fail.SlotEmpty(Enemy.hit#func_2) @Enemy.hit#func_2 {
        failed(y_28) -> failed19(y_28)
    }
failed19(z_29: Fault):
    end fault(z_29)
bad20():
    ask rt.fail.BindingTerminated(Enemy.hit#func_2) @Enemy.hit#func_2 {
        failed(y_31) -> failed21(y_31)
    }
failed21(z_32: Fault):
    end fault(z_32)
ok22():
    t_13: Empty+int = load member.script.A.Enemy.hp(self_1)
    case t_13 {
        Empty() -> bad18()
        Full(o_30) -> got8(o_30)
    }
}

script.A.Enemy.as.Shared.Damageable.self.hit(Ctx, script.A.Enemy, { A0(), A1(int) }) -> (int) {
start0(ctx_0: Ctx, self_1: script.A.Enemy, args_2: { A0(), A1(int) }):
    case args_2 {
        A0() -> A02()
        A1(c_6) -> A13(c_6)
    }
out1(r_7: { A0(), A1(int), A2(int, bool) }):
    ok_14: bool = check depthOk(@rt.depth())
    case ok_14 {
        false() -> bad6()
        true() -> ok8()
    }
A02():
    t_3: { A0(), A1(int), A2(int, bool) } = pure make.A0()
    jump out1(t_3)
A13(z_4: int):
    t_5: { A0(), A1(int), A2(int, bool) } = pure make.A1(z_4)
    jump out1(t_5)
ok4(z_9: int):
    end ok(z_9)
fault5(z_11: Fault):
    end fault(z_11)
bad6():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_12) -> failed7(y_12)
    }
failed7(z_13: Fault):
    end fault(z_13)
ok8():
    call script.A.Enemy.func.hit(ctx_0, self_1, r_7) @ℓ {
        ok(y_8) -> ok4(y_8)
        fault(y_10) -> fault5(y_10)
    }
}

script.A.func.strike(Ctx, script.Shared.Damageable) -> (int) {
start0(ctx_0: Ctx, d_1: script.Shared.Damageable):
    t_2: Unowned[script.Shared.Damageable] = pure view(d_1)
    t_3: { A0(), A1(int) } = pure make.A0()
    ok_26: bool = check @rt.binding_live.script.Shared.Damageable(t_2)
    case ok_26 {
        false() -> bad16()
        true() -> ok22()
    }
ok1(z_5: int):
    t_6: Unowned[script.Shared.Damageable] = pure view(d_1)
    t_7: { A0(), A1(int) } = pure make.A1(3)
    ok_18: bool = check @rt.binding_live.script.Shared.Damageable(t_6)
    case ok_18 {
        false() -> bad6()
        true() -> ok12()
    }
ok2(z_9: int):
    t_10: int = pure addInt(z_5, z_9)
    ask value.drop[script.Shared.Damageable](d_1) @ℓ {
        done() -> rel3()
    }
rel3():
    end ok(t_10)
fault4(z_12: Fault):
    ask value.drop[script.Shared.Damageable](d_1) @ℓ {
        done() -> rel5()
    }
rel5():
    end fault(z_12)
bad6():
    ask rt.fail.BindingTerminated(strike#func_10) @strike#func_10 {
        failed(y_13) -> failed7(y_13)
    }
failed7(z_14: Fault):
    ask value.drop[script.Shared.Damageable](d_1) @ℓ {
        done() -> rel8()
    }
rel8():
    end fault(z_14)
bad9():
    ask rt.fail.CallDepth(strike#func_10) @strike#func_10 {
        failed(y_15) -> failed10(y_15)
    }
failed10(z_16: Fault):
    ask value.drop[script.Shared.Damageable](d_1) @ℓ {
        done() -> rel11()
    }
rel11():
    end fault(z_16)
ok12():
    ok_17: bool = check depthOk(@rt.depth())
    case ok_17 {
        false() -> bad9()
        true() -> ok13()
    }
ok13():
    call dispatch script.Shared.Damageable.self.hit(ctx_0, t_6, t_7) @strike#func_10 {
        ok(y_8) -> ok2(y_8)
        fault(y_11) -> fault4(y_11)
    }
fault14(z_20: Fault):
    ask value.drop[script.Shared.Damageable](d_1) @ℓ {
        done() -> rel15()
    }
rel15():
    end fault(z_20)
bad16():
    ask rt.fail.BindingTerminated(strike#func_6) @strike#func_6 {
        failed(y_21) -> failed17(y_21)
    }
failed17(z_22: Fault):
    ask value.drop[script.Shared.Damageable](d_1) @ℓ {
        done() -> rel18()
    }
rel18():
    end fault(z_22)
bad19():
    ask rt.fail.CallDepth(strike#func_6) @strike#func_6 {
        failed(y_23) -> failed20(y_23)
    }
failed20(z_24: Fault):
    ask value.drop[script.Shared.Damageable](d_1) @ℓ {
        done() -> rel21()
    }
rel21():
    end fault(z_24)
ok22():
    ok_25: bool = check depthOk(@rt.depth())
    case ok_25 {
        false() -> bad19()
        true() -> ok23()
    }
ok23():
    call dispatch script.Shared.Damageable.self.hit(ctx_0, t_2, t_3) @strike#func_6 {
        ok(y_4) -> ok1(y_4)
        fault(y_19) -> fault14(y_19)
    }
}
