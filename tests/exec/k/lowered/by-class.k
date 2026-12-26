type Task[R] = class
type Object = class
type RefCounted = class extends Object
type Node = class extends Object
type script.Hit = interface
type script.Base = class extends Node bound implements [script.Hit]
type script.Sub = class extends script.Base bound
type script.Low = class extends script.Sub bound
type script.Kept = class extends RefCounted bound implements [script.Hit]
storage rt.binding_live.script.Base(script.Base): bool ro shared empty BindingTerminated
storage rt.binding_live.script.Hit(script.Hit): bool ro shared empty BindingTerminated
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request value.drop[script.Hit](script.Hit) take [0] yields releases { done() }
request test.note(int) yields { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Base.self.hurt(Ctx, script.Base, int) -> (int) ctx sync slot delta 1 pre @rt.binding_live.script.Base(#1) else BindingTerminated { ok fault }
contract script.Hit.self.hurt(Ctx, Unowned[script.Hit], int) -> (int) ctx sync slot delta 1 pre @rt.binding_live.script.Hit(#1) else BindingTerminated { ok fault }
contract script.Base.func.hurt(Ctx, script.Base, int) -> (int) ctx sync delta 1 { ok fault }
contract script.Base.func.twice(Ctx, script.Base, int) -> (int) ctx sync delta 1 { ok fault }
contract script.Sub.func.hurt(Ctx, script.Sub, int) -> (int) ctx sync delta 1 { ok fault }
contract script.Kept.func.hurt(Ctx, Unowned[script.Kept], int) -> (int) ctx sync delta 1 { ok fault }
contract script.A.func.strike(Ctx, script.Hit, int) -> (int) ctx sync delta 1 { ok fault }
contract script.A.func.again(Ctx, script.Hit, int) -> (int) ctx sync delta 1 { ok fault }
impl script.Base: script.Base.self.hurt = script.Base.func.hurt
impl script.Base: script.Hit.self.hurt = script.Base.func.hurt
impl script.Sub: script.Base.self.hurt = script.Sub.func.hurt
impl script.Sub: script.Hit.self.hurt = script.Sub.func.hurt
impl script.Kept: script.Hit.self.hurt = script.Kept.func.hurt
block script.Base.func.twice ok1 uses [ctx_0, self_1, n_2]
block script.Base.func.twice ok2 uses [ctx_0, self_1, n_2, z_4]
block script.Base.func.twice bad4 uses [ctx_0, self_1, n_2, z_4]
block script.Base.func.twice bad6 uses [ctx_0, self_1, n_2, z_4]
block script.Base.func.twice ok8 uses [ctx_0, self_1, n_2, z_4] facts [@rt.binding_live.script.Base(self_1)]
block script.Base.func.twice ok9 uses [ctx_0, self_1, n_2, z_4] facts [@rt.binding_live.script.Base(self_1), depthOk(@rt.depth())]
block script.Base.func.twice bad11 uses [ctx_0, self_1, n_2]
block script.Base.func.twice bad13 uses [ctx_0, self_1, n_2]
block script.Base.func.twice ok15 uses [ctx_0, self_1, n_2] facts [@rt.binding_live.script.Base(self_1)]
block script.Base.func.twice ok16 uses [ctx_0, self_1, n_2] facts [@rt.binding_live.script.Base(self_1), depthOk(@rt.depth())]
block script.Sub.func.hurt ok1 uses [ctx_0, self_1, n_2]
block script.Sub.func.hurt bad3 uses [ctx_0, self_1, n_2, t_3]
block script.Sub.func.hurt ok5 uses [ctx_0, self_1, n_2, t_3] facts [depthOk(@rt.depth())]
block script.Kept.func.hurt done1 uses [ctx_0, self_1, n_2]
block script.A.func.strike ok1 uses [ctx_0, d_1, n_2]
block script.A.func.strike rel2 uses [z_5]
block script.A.func.strike fault3 uses [d_1]
block script.A.func.strike rel4 uses [z_7]
block script.A.func.strike bad5 uses [ctx_0, d_1, n_2, t_3]
block script.A.func.strike failed6 uses [d_1]
block script.A.func.strike rel7 uses [z_9]
block script.A.func.strike bad8 uses [ctx_0, d_1, n_2, t_3]
block script.A.func.strike failed9 uses [d_1]
block script.A.func.strike rel10 uses [z_11]
block script.A.func.strike ok11 uses [ctx_0, d_1, n_2, t_3] facts [@rt.binding_live.script.Hit(t_3)]
block script.A.func.strike ok12 uses [ctx_0, d_1, n_2, t_3] facts [@rt.binding_live.script.Hit(t_3), depthOk(@rt.depth())]
block script.A.func.again ok1 uses [ctx_0, d_1, n_2]
block script.A.func.again ok2 uses [ctx_0, d_1, n_2, z_5]
block script.A.func.again rel3 uses [t_9]
block script.A.func.again fault4 uses [d_1]
block script.A.func.again rel5 uses [z_11]
block script.A.func.again bad6 uses [ctx_0, d_1, n_2, z_5, t_6]
block script.A.func.again failed7 uses [d_1]
block script.A.func.again rel8 uses [z_13]
block script.A.func.again bad9 uses [ctx_0, d_1, n_2, z_5, t_6]
block script.A.func.again failed10 uses [d_1]
block script.A.func.again rel11 uses [z_15]
block script.A.func.again ok12 uses [ctx_0, d_1, n_2, z_5, t_6] facts [@rt.binding_live.script.Hit(t_6)]
block script.A.func.again ok13 uses [ctx_0, d_1, n_2, z_5, t_6] facts [@rt.binding_live.script.Hit(t_6), depthOk(@rt.depth())]
block script.A.func.again fault14 uses [d_1]
block script.A.func.again rel15 uses [z_19]
block script.A.func.again bad16 uses [ctx_0, d_1, n_2, t_3]
block script.A.func.again failed17 uses [d_1]
block script.A.func.again rel18 uses [z_21]
block script.A.func.again bad19 uses [ctx_0, d_1, n_2, t_3]
block script.A.func.again failed20 uses [d_1]
block script.A.func.again rel21 uses [z_23]
block script.A.func.again ok22 uses [ctx_0, d_1, n_2, t_3] facts [@rt.binding_live.script.Hit(t_3)]
block script.A.func.again ok23 uses [ctx_0, d_1, n_2, t_3] facts [@rt.binding_live.script.Hit(t_3), depthOk(@rt.depth())]

script.Base.func.hurt(Ctx, script.Base, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.Base, n_2: int):
    end ok(n_2)
}

script.Base.func.twice(Ctx, script.Base, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.Base, n_2: int):
    ok_23: bool = check @rt.binding_live.script.Base(self_1)
    case ok_23 {
        false() -> bad11()
        true() -> ok15()
    }
ok1(z_4: int):
    ok_15: bool = check @rt.binding_live.script.Base(self_1)
    case ok_15 {
        false() -> bad4()
        true() -> ok8()
    }
ok2(z_6: int):
    t_7: int = pure addInt(z_4, z_6)
    end ok(t_7)
fault3(z_9: Fault):
    end fault(z_9)
bad4():
    ask rt.fail.BindingTerminated(ℓ) @ℓ {
        failed(y_10) -> failed5(y_10)
    }
failed5(z_11: Fault):
    end fault(z_11)
bad6():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_12) -> failed7(y_12)
    }
failed7(z_13: Fault):
    end fault(z_13)
ok8():
    ok_14: bool = check depthOk(@rt.depth())
    case ok_14 {
        false() -> bad6()
        true() -> ok9()
    }
ok9():
    call dispatch script.Base.self.hurt(ctx_0, self_1, 1) @ℓ {
        ok(y_5) -> ok2(y_5)
        fault(y_8) -> fault3(y_8)
    }
fault10(z_17: Fault):
    end fault(z_17)
bad11():
    ask rt.fail.BindingTerminated(ℓ) @ℓ {
        failed(y_18) -> failed12(y_18)
    }
failed12(z_19: Fault):
    end fault(z_19)
bad13():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_20) -> failed14(y_20)
    }
failed14(z_21: Fault):
    end fault(z_21)
ok15():
    ok_22: bool = check depthOk(@rt.depth())
    case ok_22 {
        false() -> bad13()
        true() -> ok16()
    }
ok16():
    call dispatch script.Base.self.hurt(ctx_0, self_1, n_2) @ℓ {
        ok(y_3) -> ok1(y_3)
        fault(y_16) -> fault10(y_16)
    }
}

script.Sub.func.hurt(Ctx, script.Sub, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.Sub, n_2: int):
    t_3: script.Base = pure view(self_1)
    ok_11: bool = check depthOk(@rt.depth())
    case ok_11 {
        false() -> bad3()
        true() -> ok5()
    }
ok1(z_5: int):
    t_6: int = pure mulInt(z_5, 10)
    end ok(t_6)
fault2(z_8: Fault):
    end fault(z_8)
bad3():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_9) -> failed4(y_9)
    }
failed4(z_10: Fault):
    end fault(z_10)
ok5():
    call script.Base.func.hurt(ctx_0, t_3, n_2) @ℓ {
        ok(y_4) -> ok1(y_4)
        fault(y_7) -> fault2(y_7)
    }
}

script.Kept.func.hurt(Ctx, Unowned[script.Kept], int) -> (int) {
start0(ctx_0: Ctx, self_1: Unowned[script.Kept], n_2: int):
    ask test.note(n_2) @ℓ {
        done() -> done1()
    }
done1():
    t_3: int = pure negInt(n_2)
    end ok(t_3)
}

script.A.func.strike(Ctx, script.Hit, int) -> (int) {
start0(ctx_0: Ctx, d_1: script.Hit, n_2: int):
    t_3: Unowned[script.Hit] = pure view(d_1)
    ok_13: bool = check @rt.binding_live.script.Hit(t_3)
    case ok_13 {
        false() -> bad5()
        true() -> ok11()
    }
ok1(z_5: int):
    ask value.drop[script.Hit](d_1) @ℓ {
        done() -> rel2()
    }
rel2():
    end ok(z_5)
fault3(z_7: Fault):
    ask value.drop[script.Hit](d_1) @ℓ {
        done() -> rel4()
    }
rel4():
    end fault(z_7)
bad5():
    ask rt.fail.BindingTerminated(ℓ) @ℓ {
        failed(y_8) -> failed6(y_8)
    }
failed6(z_9: Fault):
    ask value.drop[script.Hit](d_1) @ℓ {
        done() -> rel7()
    }
rel7():
    end fault(z_9)
bad8():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_10) -> failed9(y_10)
    }
failed9(z_11: Fault):
    ask value.drop[script.Hit](d_1) @ℓ {
        done() -> rel10()
    }
rel10():
    end fault(z_11)
ok11():
    ok_12: bool = check depthOk(@rt.depth())
    case ok_12 {
        false() -> bad8()
        true() -> ok12()
    }
ok12():
    call dispatch script.Hit.self.hurt(ctx_0, t_3, n_2) @ℓ {
        ok(y_4) -> ok1(y_4)
        fault(y_6) -> fault3(y_6)
    }
}

script.A.func.again(Ctx, script.Hit, int) -> (int) {
start0(ctx_0: Ctx, d_1: script.Hit, n_2: int):
    t_3: Unowned[script.Hit] = pure view(d_1)
    ok_25: bool = check @rt.binding_live.script.Hit(t_3)
    case ok_25 {
        false() -> bad16()
        true() -> ok22()
    }
ok1(z_5: int):
    t_6: Unowned[script.Hit] = pure view(d_1)
    ok_17: bool = check @rt.binding_live.script.Hit(t_6)
    case ok_17 {
        false() -> bad6()
        true() -> ok12()
    }
ok2(z_8: int):
    t_9: int = pure addInt(z_5, z_8)
    ask value.drop[script.Hit](d_1) @ℓ {
        done() -> rel3()
    }
rel3():
    end ok(t_9)
fault4(z_11: Fault):
    ask value.drop[script.Hit](d_1) @ℓ {
        done() -> rel5()
    }
rel5():
    end fault(z_11)
bad6():
    ask rt.fail.BindingTerminated(ℓ) @ℓ {
        failed(y_12) -> failed7(y_12)
    }
failed7(z_13: Fault):
    ask value.drop[script.Hit](d_1) @ℓ {
        done() -> rel8()
    }
rel8():
    end fault(z_13)
bad9():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_14) -> failed10(y_14)
    }
failed10(z_15: Fault):
    ask value.drop[script.Hit](d_1) @ℓ {
        done() -> rel11()
    }
rel11():
    end fault(z_15)
ok12():
    ok_16: bool = check depthOk(@rt.depth())
    case ok_16 {
        false() -> bad9()
        true() -> ok13()
    }
ok13():
    call dispatch script.Hit.self.hurt(ctx_0, t_6, 1) @ℓ {
        ok(y_7) -> ok2(y_7)
        fault(y_10) -> fault4(y_10)
    }
fault14(z_19: Fault):
    ask value.drop[script.Hit](d_1) @ℓ {
        done() -> rel15()
    }
rel15():
    end fault(z_19)
bad16():
    ask rt.fail.BindingTerminated(ℓ) @ℓ {
        failed(y_20) -> failed17(y_20)
    }
failed17(z_21: Fault):
    ask value.drop[script.Hit](d_1) @ℓ {
        done() -> rel18()
    }
rel18():
    end fault(z_21)
bad19():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_22) -> failed20(y_22)
    }
failed20(z_23: Fault):
    ask value.drop[script.Hit](d_1) @ℓ {
        done() -> rel21()
    }
rel21():
    end fault(z_23)
ok22():
    ok_24: bool = check depthOk(@rt.depth())
    case ok_24 {
        false() -> bad19()
        true() -> ok23()
    }
ok23():
    call dispatch script.Hit.self.hurt(ctx_0, t_3, n_2) @ℓ {
        ok(y_4) -> ok1(y_4)
        fault(y_18) -> fault14(y_18)
    }
}
