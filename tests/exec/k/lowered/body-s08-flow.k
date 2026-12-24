type Object = class
type Node = class extends Object
type script.Flow = class extends Node bound
type Task[R] = class
storage member.script.Flow.count(script.Flow): int shared pre @rt.binding_live.script.Flow(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Flow(script.Flow): bool ro shared empty BindingTerminated
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Flow.var.count(Ctx, script.Flow) -> (int) delta 1 { ok fault stop }
contract script.Flow.class.attach(Ctx, script.Flow) -> () ctx sync final { ok fault }
contract script.Flow.bump(Ctx, script.Flow) -> (int) delta 1 { ok fault stop }
contract script.Flow.add(Ctx, script.Flow) -> (int) delta 1 { ok fault stop }
contract script.Flow.chain(Ctx, script.Flow, int) -> (int) delta 1 { ok fault stop }
contract script.Flow.branch(Ctx, script.Flow, bool) -> (int) delta 1 { ok fault stop }
contract script.Flow.early(Ctx, script.Flow, int) -> (int) delta 1 { ok fault stop }
contract script.Flow.pick(Ctx, script.Flow, int) -> (int) delta 1 { ok fault stop }
contract script.Flow.forever(Ctx, script.Flow) -> (int) delta 1 { ok fault stop }
contract script.Flow.always(Ctx, script.Flow, int) -> (int) delta 1 { ok fault stop }
contract script.Flow.never(Ctx, script.Flow, int) -> (int) delta 1 { ok fault stop }
contract script.Flow.short_or(Ctx, script.Flow) -> (int) delta 1 { ok fault stop }
contract script.Flow.short_and(Ctx, script.Flow) -> (int) delta 1 { ok fault stop }
block script.Flow.var.count halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Flow.var.count go2 uses [ctx_0, self_1]
block script.Flow.var.count chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Flow.class.attach ok1 uses [ctx_0, self_1]
block script.Flow.class.attach bad2 uses [ctx_0, self_1, z_3]
block script.Flow.class.attach ok4 uses [ctx_0, self_1, z_3] facts [@rt.binding_live.script.Flow(self_1)]
block script.Flow.class.attach bad6 uses [ctx_0, self_1]
block script.Flow.class.attach ok8 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Flow.bump halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Flow.bump go2 uses [ctx_0, self_1]
block script.Flow.bump chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Flow.bump bad4 uses [ctx_0, self_1]
block script.Flow.bump ok6 uses [ctx_0, self_1] facts [@rt.binding_live.script.Flow(self_1)]
block script.Flow.add out1 uses [ctx_0, self_1]
block script.Flow.add got2 uses [ctx_0, self_1]
block script.Flow.add false3 uses [ctx_0, self_1]
block script.Flow.add true5 uses [ctx_0, self_1]
block script.Flow.add ok6 uses [ctx_0, self_1]
block script.Flow.add halt7 uses [ctx_0] facts [isRun(ctx_0)]
block script.Flow.add go8 uses [ctx_0, self_1, z_7]
block script.Flow.add chk9 uses [ctx_0, self_1, z_7] facts [isRun(ctx_0)]
block script.Flow.add stop11 uses [ctx_0] facts [isRun(ctx_0)]
block script.Flow.add bad12 uses [ctx_0, self_1]
block script.Flow.add ok14 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Flow.add bad15 uses [ctx_0, self_1]
block script.Flow.add got17 uses [ctx_0, self_1, r_24]
block script.Flow.add got18 uses [ctx_0, self_1, r_24]
block script.Flow.add halt19 uses [ctx_0] facts [isRun(ctx_0)]
block script.Flow.add go20 uses [ctx_0, self_1, r_24, z_30]
block script.Flow.add chk21 uses [ctx_0, self_1, r_24, z_30] facts [isRun(ctx_0)]
block script.Flow.add bad22 uses [ctx_0, self_1, r_24]
block script.Flow.add bad24 uses [ctx_0, self_1, r_24]
block script.Flow.add ok26 uses [ctx_0, self_1, r_24] facts [@rt.binding_live.script.Flow(self_1)]
block script.Flow.add bad27 uses [ctx_0, self_1, r_24, t_27]
block script.Flow.add ok29 uses [ctx_0, self_1, r_24, t_27] facts [@rt.binding_live.script.Flow(self_1)]
block script.Flow.add bad30 uses [ctx_0, self_1, r_24]
block script.Flow.add bad32 uses [ctx_0, self_1, r_24]
block script.Flow.add ok34 uses [ctx_0, self_1, r_24] facts [@rt.binding_live.script.Flow(self_1)]
block script.Flow.chain out1 uses [ctx_0, self_1, n_0_2]
block script.Flow.chain head_2 uses [ctx_0, self_1, n_0_2]
block script.Flow.chain out3 uses [ctx_0, self_1, n_0_2, n_1_3, a_1_4, b_1_5]
block script.Flow.chain false4 uses [ctx_0, self_1, n_0_2, n_1_3, a_1_4, b_1_5]
block script.Flow.chain true5 uses [ctx_0, self_1, n_0_2, n_1_3, a_1_4, b_1_5]
block script.Flow.chain halt6 uses [ctx_0] facts [isRun(ctx_0)]
block script.Flow.chain go7 uses [ctx_0, self_1, n_0_2, r_12, r_13, t_14]
block script.Flow.chain chk8 uses [ctx_0, self_1, n_0_2, r_12, r_13, t_14] facts [isRun(ctx_0)]
block script.Flow.branch out1 uses [ctx_0, self_1, c_0_2]
block script.Flow.branch next_2 uses [ctx_0, self_1, c_0_2]
block script.Flow.branch false4 uses [ctx_0, self_1, c_0_2]
block script.Flow.branch true5 uses [ctx_0, self_1, c_0_2]
block script.Flow.branch halt6 uses [ctx_0] facts [isRun(ctx_0)]
block script.Flow.branch go7 uses [ctx_0, self_1, c_0_2, r_6, r_7, t_8]
block script.Flow.branch chk8 uses [ctx_0, self_1, c_0_2, r_6, r_7, t_8] facts [isRun(ctx_0)]
block script.Flow.early false2 uses [ctx_0, self_1, a_0_2]
block script.Flow.early halt3 uses [ctx_0] facts [isRun(ctx_0)]
block script.Flow.early go4 uses [ctx_0, self_1, a_0_2]
block script.Flow.early chk5 uses [ctx_0, self_1, a_0_2] facts [isRun(ctx_0)]
block script.Flow.early true6 uses [ctx_0, self_1, a_0_2]
block script.Flow.early halt7 uses [ctx_0] facts [isRun(ctx_0)]
block script.Flow.early go8 uses [ctx_0, self_1, a_0_2]
block script.Flow.early chk9 uses [ctx_0, self_1, a_0_2] facts [isRun(ctx_0)]
block script.Flow.pick false2 uses [ctx_0, self_1, a_0_2]
block script.Flow.pick halt3 uses [ctx_0] facts [isRun(ctx_0)]
block script.Flow.pick go4 uses [ctx_0, self_1, a_0_2]
block script.Flow.pick chk5 uses [ctx_0, self_1, a_0_2] facts [isRun(ctx_0)]
block script.Flow.pick true6 uses [ctx_0, self_1, a_0_2]
block script.Flow.pick halt7 uses [ctx_0] facts [isRun(ctx_0)]
block script.Flow.pick go8 uses [ctx_0, self_1, a_0_2]
block script.Flow.pick chk9 uses [ctx_0, self_1, a_0_2] facts [isRun(ctx_0)]
block script.Flow.forever head_2 uses [ctx_0, self_1]
block script.Flow.always halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Flow.always go2 uses [ctx_0, self_1, n_0_2]
block script.Flow.always chk3 uses [ctx_0, self_1, n_0_2] facts [isRun(ctx_0)]
block script.Flow.never halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Flow.never go2 uses [ctx_0, self_1, n_0_2]
block script.Flow.never chk3 uses [ctx_0, self_1, n_0_2] facts [isRun(ctx_0)]
block script.Flow.short_or head_2 uses [ctx_0, self_1]
block script.Flow.short_and head_2 uses [ctx_0, self_1]

script.Flow.var.count(Ctx, script.Flow) -> (int) {
start0(ctx_0: Ctx, self_1: script.Flow):
    case ctx_0 {
        sync(i_6) -> go2()
        run(t_7) -> chk3(t_7)
    }
halt1(z_2: Reason):
    end stop(z_2)
go2():
    end ok(0)
chk3(z_3: &Task):
    plan_4: Empty+Reason = load rt.task_plan(z_3)
    case plan_4 {
        Empty() -> go2()
        Full(r_5) -> halt1(r_5)
    }
}

script.Flow.class.attach(Ctx, script.Flow) -> () {
start0(ctx_0: Ctx, self_1: script.Flow):
    ok_12: bool = check depthOk(@rt.depth())
    case ok_12 {
        false() -> bad6()
        true() -> ok8()
    }
ok1(z_3: int):
    ok_7: bool = check @rt.binding_live.script.Flow(self_1)
    case ok_7 {
        false() -> bad2()
        true() -> ok4()
    }
bad2():
    ask rt.fail.BindingTerminated(count#init_0) @count#init_0 {
        failed(y_5) -> failed3(y_5)
    }
failed3(z_6: Fault):
    end fault(z_6)
ok4():
    old_4: Empty+int = swap member.script.Flow.count(self_1, Full(z_3))
    end ok()
fault5(z_9: Fault):
    end fault(z_9)
bad6():
    ask rt.fail.CallDepth(count#init_0) @count#init_0 {
        failed(y_10) -> failed7(y_10)
    }
failed7(z_11: Fault):
    end fault(z_11)
ok8():
    call script.Flow.var.count(ctx_0, self_1) @count#init_0 {
        ok(y_2) -> ok1(y_2)
        fault(y_8) -> fault5(y_8)
    }
}

script.Flow.bump(Ctx, script.Flow) -> (int) {
start0(ctx_0: Ctx, self_1: script.Flow):
    ok_11: bool = check @rt.binding_live.script.Flow(self_1)
    case ok_11 {
        false() -> bad4()
        true() -> ok6()
    }
halt1(z_3: Reason):
    end stop(z_3)
go2():
    end ok(1)
chk3(z_4: &Task):
    plan_5: Empty+Reason = load rt.task_plan(z_4)
    case plan_5 {
        Empty() -> go2()
        Full(r_6) -> halt1(r_6)
    }
bad4():
    ask rt.fail.BindingTerminated(bump#func_1) @bump#func_1 {
        failed(y_9) -> failed5(y_9)
    }
failed5(z_10: Fault):
    end fault(z_10)
ok6():
    old_2: Empty+int = swap member.script.Flow.count(self_1, Full(10))
    case ctx_0 {
        sync(i_7) -> go2()
        run(t_8) -> chk3(t_8)
    }
}

script.Flow.add(Ctx, script.Flow) -> (int) {
start0(ctx_0: Ctx, self_1: script.Flow):
    t_2: Empty+bool = load rt.binding_live.script.Flow(self_1)
    case t_2 {
        Empty() -> bad15()
        Full(o_23) -> got2(o_23)
    }
out1(r_24: int):
    ok_51: bool = check @rt.binding_live.script.Flow(self_1)
    case ok_51 {
        false() -> bad32()
        true() -> ok34()
    }
got2(z_3: bool):
    case z_3 {
        false() -> false3()
        true() -> true5()
    }
false3():
    ask rt.fail.BindingTerminated(add#func_5) @add#func_5 {
        failed(y_4) -> failed4(y_4)
    }
failed4(z_5: Fault):
    end fault(z_5)
true5():
    ok_20: bool = check depthOk(@rt.depth())
    case ok_20 {
        false() -> bad12()
        true() -> ok14()
    }
ok6(z_7: int):
    case ctx_0 {
        sync(i_12) -> go8()
        run(t_13) -> chk9(t_13)
    }
halt7(z_8: Reason):
    end stop(z_8)
go8():
    jump out1(z_7)
chk9(z_9: &Task):
    plan_10: Empty+Reason = load rt.task_plan(z_9)
    case plan_10 {
        Empty() -> go8()
        Full(r_11) -> halt7(r_11)
    }
fault10(z_15: Fault):
    end fault(z_15)
stop11(z_17: Reason):
    end stop(z_17)
bad12():
    ask rt.fail.CallDepth(add#func_5) @add#func_5 {
        failed(y_18) -> failed13(y_18)
    }
failed13(z_19: Fault):
    end fault(z_19)
ok14():
    call script.Flow.bump(ctx_0, self_1) @add#func_5 {
        ok(y_6) -> ok6(y_6)
        fault(y_14) -> fault10(y_14)
        stop(y_16) -> stop11(y_16)
    }
bad15():
    ask rt.fail.BindingTerminated(add#func_5) @add#func_5 {
        failed(y_21) -> failed16(y_21)
    }
failed16(z_22: Fault):
    end fault(z_22)
got17(z_26: int):
    t_27: int = pure addInt(z_26, r_24)
    ok_45: bool = check @rt.binding_live.script.Flow(self_1)
    case ok_45 {
        false() -> bad27()
        true() -> ok29()
    }
got18(z_30: int):
    case ctx_0 {
        sync(i_35) -> go20()
        run(t_36) -> chk21(t_36)
    }
halt19(z_31: Reason):
    end stop(z_31)
go20():
    end ok(z_30)
chk21(z_32: &Task):
    plan_33: Empty+Reason = load rt.task_plan(z_32)
    case plan_33 {
        Empty() -> go20()
        Full(r_34) -> halt19(r_34)
    }
bad22():
    ask rt.fail.SlotEmpty(add#func_7) @add#func_7 {
        failed(y_37) -> failed23(y_37)
    }
failed23(z_38: Fault):
    end fault(z_38)
bad24():
    ask rt.fail.BindingTerminated(add#func_7) @add#func_7 {
        failed(y_40) -> failed25(y_40)
    }
failed25(z_41: Fault):
    end fault(z_41)
ok26():
    t_29: Empty+int = load member.script.Flow.count(self_1)
    case t_29 {
        Empty() -> bad22()
        Full(o_39) -> got18(o_39)
    }
bad27():
    ask rt.fail.BindingTerminated(add#func_1) @add#func_1 {
        failed(y_43) -> failed28(y_43)
    }
failed28(z_44: Fault):
    end fault(z_44)
ok29():
    old_28: Empty+int = swap member.script.Flow.count(self_1, Full(t_27))
    ok_42: bool = check @rt.binding_live.script.Flow(self_1)
    case ok_42 {
        false() -> bad24()
        true() -> ok26()
    }
bad30():
    ask rt.fail.SlotEmpty(add#func_2) @add#func_2 {
        failed(y_46) -> failed31(y_46)
    }
failed31(z_47: Fault):
    end fault(z_47)
bad32():
    ask rt.fail.BindingTerminated(add#func_2) @add#func_2 {
        failed(y_49) -> failed33(y_49)
    }
failed33(z_50: Fault):
    end fault(z_50)
ok34():
    t_25: Empty+int = load member.script.Flow.count(self_1)
    case t_25 {
        Empty() -> bad30()
        Full(o_48) -> got17(o_48)
    }
}

script.Flow.chain(Ctx, script.Flow, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.Flow, n_0_2: int):
    jump head_2(n_0_2, 0, 0)
out1(r_12: int, r_13: int):
    t_14: int = pure addInt(r_12, r_13)
    case ctx_0 {
        sync(i_19) -> go7()
        run(t_20) -> chk8(t_20)
    }
head_2(n_1_3: int, a_1_4: int, b_1_5: int):
    t_6: bool = pure ltInt(0, n_1_3)
    case t_6 {
        false() -> false4()
        true() -> true5()
    }
out3(r_10: int, r_11: int):
    jump out1(r_10, r_11)
false4():
    jump out3(a_1_4, b_1_5)
true5():
    t_7: int = pure subInt(n_1_3, 1)
    t_8: int = pure addInt(t_7, 1)
    t_9: int = pure mulInt(t_8, 2)
    jump head_2(t_7, t_8, t_9)
halt6(z_15: Reason):
    end stop(z_15)
go7():
    end ok(t_14)
chk8(z_16: &Task):
    plan_17: Empty+Reason = load rt.task_plan(z_16)
    case plan_17 {
        Empty() -> go7()
        Full(r_18) -> halt6(r_18)
    }
}

script.Flow.branch(Ctx, script.Flow, bool) -> (int) {
start0(ctx_0: Ctx, self_1: script.Flow, c_0_2: bool):
    case c_0_2 {
        false() -> false4()
        true() -> true5()
    }
out1(r_6: int, r_7: int):
    t_8: int = pure addInt(r_6, r_7)
    case ctx_0 {
        sync(i_13) -> go7()
        run(t_14) -> chk8(t_14)
    }
next_2(x_2_3: int, y_1_4: int):
    jump out1(x_2_3, y_1_4)
out3():
    jump out3()
false4():
    jump next_2(0, 0)
true5():
    t_5: int = pure addInt(1, 1)
    jump next_2(1, t_5)
halt6(z_9: Reason):
    end stop(z_9)
go7():
    end ok(t_8)
chk8(z_10: &Task):
    plan_11: Empty+Reason = load rt.task_plan(z_10)
    case plan_11 {
        Empty() -> go7()
        Full(r_12) -> halt6(r_12)
    }
}

script.Flow.early(Ctx, script.Flow, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.Flow, a_0_2: int):
    t_3: bool = pure ltInt(0, a_0_2)
    case t_3 {
        false() -> false2()
        true() -> true6()
    }
out1():
    jump out1()
false2():
    case ctx_0 {
        sync(i_8) -> go4()
        run(t_9) -> chk5(t_9)
    }
halt3(z_4: Reason):
    end stop(z_4)
go4():
    end ok(2)
chk5(z_5: &Task):
    plan_6: Empty+Reason = load rt.task_plan(z_5)
    case plan_6 {
        Empty() -> go4()
        Full(r_7) -> halt3(r_7)
    }
true6():
    case ctx_0 {
        sync(i_14) -> go8()
        run(t_15) -> chk9(t_15)
    }
halt7(z_10: Reason):
    end stop(z_10)
go8():
    end ok(1)
chk9(z_11: &Task):
    plan_12: Empty+Reason = load rt.task_plan(z_11)
    case plan_12 {
        Empty() -> go8()
        Full(r_13) -> halt7(r_13)
    }
}

script.Flow.pick(Ctx, script.Flow, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.Flow, a_0_2: int):
    t_3: bool = pure ltInt(0, a_0_2)
    case t_3 {
        false() -> false2()
        true() -> true6()
    }
out1():
    jump out1()
false2():
    case ctx_0 {
        sync(i_8) -> go4()
        run(t_9) -> chk5(t_9)
    }
halt3(z_4: Reason):
    end stop(z_4)
go4():
    end ok(2)
chk5(z_5: &Task):
    plan_6: Empty+Reason = load rt.task_plan(z_5)
    case plan_6 {
        Empty() -> go4()
        Full(r_7) -> halt3(r_7)
    }
true6():
    case ctx_0 {
        sync(i_14) -> go8()
        run(t_15) -> chk9(t_15)
    }
halt7(z_10: Reason):
    end stop(z_10)
go8():
    end ok(1)
chk9(z_11: &Task):
    plan_12: Empty+Reason = load rt.task_plan(z_11)
    case plan_12 {
        Empty() -> go8()
        Full(r_13) -> halt7(r_13)
    }
}

script.Flow.forever(Ctx, script.Flow) -> (int) {
start0(ctx_0: Ctx, self_1: script.Flow):
    jump head_2()
out1():
    jump out1()
head_2():
    jump head_2()
}

script.Flow.always(Ctx, script.Flow, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.Flow, n_0_2: int):
    case ctx_0 {
        sync(i_7) -> go2()
        run(t_8) -> chk3(t_8)
    }
halt1(z_3: Reason):
    end stop(z_3)
go2():
    end ok(n_0_2)
chk3(z_4: &Task):
    plan_5: Empty+Reason = load rt.task_plan(z_4)
    case plan_5 {
        Empty() -> go2()
        Full(r_6) -> halt1(r_6)
    }
}

script.Flow.never(Ctx, script.Flow, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.Flow, n_0_2: int):
    case ctx_0 {
        sync(i_7) -> go2()
        run(t_8) -> chk3(t_8)
    }
halt1(z_3: Reason):
    end stop(z_3)
go2():
    end ok(n_0_2)
chk3(z_4: &Task):
    plan_5: Empty+Reason = load rt.task_plan(z_4)
    case plan_5 {
        Empty() -> go2()
        Full(r_6) -> halt1(r_6)
    }
}

script.Flow.short_or(Ctx, script.Flow) -> (int) {
start0(ctx_0: Ctx, self_1: script.Flow):
    jump head_2()
out1():
    jump out1()
head_2():
    jump head_2()
}

script.Flow.short_and(Ctx, script.Flow) -> (int) {
start0(ctx_0: Ctx, self_1: script.Flow):
    jump head_2()
out1():
    jump out1()
head_2():
    jump head_2()
}
