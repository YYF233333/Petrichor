type Object = class
type Node = class extends Object
type script.Ops = class extends Node bound
type Task[R] = class
storage rt.task_plan(Task): Reason ro shared
request rt.fail.IntDivByZero(Site) fails IntDivByZero { failed(Fault) fault }
contract script.Ops.class.attach(Ctx, script.Ops) -> () ctx sync final { ok fault }
contract script.Ops.arith(Ctx, script.Ops, int, int) -> (int) delta 1 { ok fault stop }
contract script.Ops.compare(Ctx, script.Ops, int, int) -> (bool) delta 1 { ok fault stop }
block script.Ops.arith halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Ops.arith go2 uses [ctx_0, self_1, a_0_2, b_0_3, t_9, t_10]
block script.Ops.arith chk3 uses [ctx_0, self_1, a_0_2, b_0_3, t_9, t_10] facts [isRun(ctx_0)]
block script.Ops.arith bad4 uses [ctx_0, self_1, a_0_2, b_0_3, t_6]
block script.Ops.arith ok6 uses [ctx_0, self_1, a_0_2, b_0_3, t_6] facts [divisorOk(b_0_3)]
block script.Ops.compare out1 uses [ctx_0, self_1, a_0_2, b_0_3, t_4, t_7, t_5, t_6, t_9]
block script.Ops.compare out2 uses [ctx_0, self_1, a_0_2, b_0_3, t_4, t_7, t_5, t_6, t_9]
block script.Ops.compare false3 uses [ctx_0, self_1, a_0_2, b_0_3, t_4, t_7, t_5, t_6, t_9]
block script.Ops.compare true4 uses [ctx_0, self_1, a_0_2, b_0_3, t_4, t_7, t_5, t_6, t_9]
block script.Ops.compare false5 uses [ctx_0, self_1, a_0_2, b_0_3, t_4, t_7, t_5, t_6, t_9]
block script.Ops.compare true6 uses [ctx_0, self_1, a_0_2, b_0_3, t_4, t_7, t_5, t_6, t_9]
block script.Ops.compare halt7 uses [ctx_0] facts [isRun(ctx_0)]
block script.Ops.compare go8 uses [ctx_0, self_1, a_0_2, b_0_3, t_4, t_7, t_5, t_6, t_9, r_14]
block script.Ops.compare chk9 uses [ctx_0, self_1, a_0_2, b_0_3, t_4, t_7, t_5, t_6, t_9, r_14] facts [isRun(ctx_0)]

script.Ops.class.attach(Ctx, script.Ops) -> () {
start0(ctx_0: Ctx, self_1: script.Ops):
    end ok()
}

script.Ops.arith(Ctx, script.Ops, int, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.Ops, a_0_2: int, b_0_3: int):
    t_4: int = pure negInt(a_0_2)
    t_5: int = pure mulInt(b_0_3, 2)
    t_6: int = pure addInt(t_4, t_5)
    ok_19: bool = check divisorOk(b_0_3)
    case ok_19 {
        false() -> bad4()
        true() -> ok6()
    }
halt1(z_11: Reason):
    end stop(z_11)
go2():
    end ok(t_10)
chk3(z_12: &Task):
    plan_13: Empty+Reason = load rt.task_plan(z_12)
    case plan_13 {
        Empty() -> go2()
        Full(r_14) -> halt1(r_14)
    }
bad4():
    ask rt.fail.IntDivByZero(arith#func_8_0) @arith#func_8_0 {
        failed(y_17) -> failed5(y_17)
    }
failed5(z_18: Fault):
    end fault(z_18)
ok6():
    t_7: int = pure divInt(a_0_2, b_0_3)
    t_8: int = pure modInt(t_7, 3)
    t_9: int = pure subInt(t_6, t_8)
    t_10: int = pure addInt(-9223372036854775808, t_9)
    case ctx_0 {
        sync(i_15) -> go2()
        run(t_16) -> chk3(t_16)
    }
}

script.Ops.compare(Ctx, script.Ops, int, int) -> (bool) {
start0(ctx_0: Ctx, self_1: script.Ops, a_0_2: int, b_0_3: int):
    t_4: bool = pure ltInt(b_0_3, a_0_2)
    t_5: int = pure addInt(a_0_2, 1)
    t_6: int = pure mulInt(b_0_3, 2)
    t_7: bool = pure leInt(t_6, t_5)
    t_8: bool = pure eqInt(a_0_2, b_0_3)
    t_9: bool = pure notBool(t_8)
    case t_4 {
        false() -> false3()
        true() -> true4()
    }
out1(r_14: bool):
    case ctx_0 {
        sync(i_19) -> go8()
        run(t_20) -> chk9(t_20)
    }
out2(r_11: bool):
    case r_11 {
        false() -> false5()
        true() -> true6()
    }
false3():
    jump out2(false)
true4():
    t_10: bool = pure notBool(t_7)
    jump out2(t_10)
false5():
    t_12: bool = pure leInt(a_0_2, b_0_3)
    t_13: bool = pure eqBool(t_9, t_12)
    jump out1(t_13)
true6():
    jump out1(true)
halt7(z_15: Reason):
    end stop(z_15)
go8():
    end ok(r_14)
chk9(z_16: &Task):
    plan_17: Empty+Reason = load rt.task_plan(z_16)
    case plan_17 {
        Empty() -> go8()
        Full(r_18) -> halt7(r_18)
    }
}
