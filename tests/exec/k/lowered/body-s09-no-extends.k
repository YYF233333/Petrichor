type Object = class
type RefCounted = class extends Object
type script.Plain = class extends RefCounted bound
type Task[R] = class
storage member.script.Plain.count(script.Plain): int shared pre @rt.binding_live.script.Plain(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Plain(script.Plain): bool ro shared empty BindingTerminated
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Plain.var.count(Ctx, Unowned[script.Plain]) -> (int) delta 1 { ok fault stop }
contract script.Plain.class.attach(Ctx, Unowned[script.Plain]) -> () ctx sync final { ok fault }
contract script.Plain.bump(Ctx, Unowned[script.Plain], int) -> (int) delta 1 { ok fault stop }
contract script.Plain.twice(Ctx, Unowned[script.Plain]) -> (int) delta 1 { ok fault stop }
block script.Plain.var.count halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Plain.var.count go2 uses [ctx_0, self_1]
block script.Plain.var.count chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Plain.class.attach ok1 uses [ctx_0, self_1]
block script.Plain.class.attach bad2 uses [ctx_0, self_1, z_3]
block script.Plain.class.attach ok4 uses [ctx_0, self_1, z_3] facts [@rt.binding_live.script.Plain(self_1)]
block script.Plain.class.attach bad6 uses [ctx_0, self_1]
block script.Plain.class.attach ok8 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Plain.bump got1 uses [ctx_0, self_1, n_0_2]
block script.Plain.bump got2 uses [ctx_0, self_1, n_0_2]
block script.Plain.bump halt3 uses [ctx_0] facts [isRun(ctx_0)]
block script.Plain.bump go4 uses [ctx_0, self_1, n_0_2, z_8]
block script.Plain.bump chk5 uses [ctx_0, self_1, n_0_2, z_8] facts [isRun(ctx_0)]
block script.Plain.bump bad6 uses [ctx_0, self_1, n_0_2]
block script.Plain.bump bad8 uses [ctx_0, self_1, n_0_2]
block script.Plain.bump ok10 uses [ctx_0, self_1, n_0_2] facts [@rt.binding_live.script.Plain(self_1)]
block script.Plain.bump bad11 uses [ctx_0, self_1, n_0_2, t_5]
block script.Plain.bump ok13 uses [ctx_0, self_1, n_0_2, t_5] facts [@rt.binding_live.script.Plain(self_1)]
block script.Plain.bump bad14 uses [ctx_0, self_1, n_0_2]
block script.Plain.bump bad16 uses [ctx_0, self_1, n_0_2]
block script.Plain.bump ok18 uses [ctx_0, self_1, n_0_2] facts [@rt.binding_live.script.Plain(self_1)]
block script.Plain.twice out1 uses [ctx_0, self_1]
block script.Plain.twice got2 uses [ctx_0, self_1]
block script.Plain.twice false3 uses [ctx_0, self_1]
block script.Plain.twice true5 uses [ctx_0, self_1]
block script.Plain.twice ok6 uses [ctx_0, self_1]
block script.Plain.twice halt7 uses [ctx_0] facts [isRun(ctx_0)]
block script.Plain.twice go8 uses [ctx_0, self_1, z_7]
block script.Plain.twice chk9 uses [ctx_0, self_1, z_7] facts [isRun(ctx_0)]
block script.Plain.twice stop11 uses [ctx_0] facts [isRun(ctx_0)]
block script.Plain.twice bad12 uses [ctx_0, self_1]
block script.Plain.twice ok14 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Plain.twice bad15 uses [ctx_0, self_1]
block script.Plain.twice out17 uses [ctx_0, self_1]
block script.Plain.twice got18 uses [ctx_0, self_1]
block script.Plain.twice false19 uses [ctx_0, self_1]
block script.Plain.twice true21 uses [ctx_0, self_1]
block script.Plain.twice ok22 uses [ctx_0, self_1]
block script.Plain.twice halt23 uses [ctx_0] facts [isRun(ctx_0)]
block script.Plain.twice go24 uses [ctx_0, self_1, z_30]
block script.Plain.twice chk25 uses [ctx_0, self_1, z_30] facts [isRun(ctx_0)]
block script.Plain.twice stop27 uses [ctx_0] facts [isRun(ctx_0)]
block script.Plain.twice bad28 uses [ctx_0, self_1]
block script.Plain.twice ok30 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Plain.twice bad31 uses [ctx_0, self_1]
block script.Plain.twice halt33 uses [ctx_0] facts [isRun(ctx_0)]
block script.Plain.twice go34 uses [ctx_0, self_1, r_47]
block script.Plain.twice chk35 uses [ctx_0, self_1, r_47] facts [isRun(ctx_0)]

script.Plain.var.count(Ctx, Unowned[script.Plain]) -> (int) {
start0(ctx_0: Ctx, self_1: Unowned[script.Plain]):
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

script.Plain.class.attach(Ctx, Unowned[script.Plain]) -> () {
start0(ctx_0: Ctx, self_1: Unowned[script.Plain]):
    ok_12: bool = check depthOk(@rt.depth())
    case ok_12 {
        false() -> bad6()
        true() -> ok8()
    }
ok1(z_3: int):
    ok_7: bool = check @rt.binding_live.script.Plain(self_1)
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
    old_4: Empty+int = swap member.script.Plain.count(self_1, Full(z_3))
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
    call script.Plain.var.count(ctx_0, self_1) @count#init_0 {
        ok(y_2) -> ok1(y_2)
        fault(y_8) -> fault5(y_8)
    }
}

script.Plain.bump(Ctx, Unowned[script.Plain], int) -> (int) {
start0(ctx_0: Ctx, self_1: Unowned[script.Plain], n_0_2: int):
    ok_29: bool = check @rt.binding_live.script.Plain(self_1)
    case ok_29 {
        false() -> bad16()
        true() -> ok18()
    }
got1(z_4: int):
    t_5: int = pure addInt(z_4, n_0_2)
    ok_23: bool = check @rt.binding_live.script.Plain(self_1)
    case ok_23 {
        false() -> bad11()
        true() -> ok13()
    }
got2(z_8: int):
    case ctx_0 {
        sync(i_13) -> go4()
        run(t_14) -> chk5(t_14)
    }
halt3(z_9: Reason):
    end stop(z_9)
go4():
    end ok(z_8)
chk5(z_10: &Task):
    plan_11: Empty+Reason = load rt.task_plan(z_10)
    case plan_11 {
        Empty() -> go4()
        Full(r_12) -> halt3(r_12)
    }
bad6():
    ask rt.fail.SlotEmpty(bump#func_5) @bump#func_5 {
        failed(y_15) -> failed7(y_15)
    }
failed7(z_16: Fault):
    end fault(z_16)
bad8():
    ask rt.fail.BindingTerminated(bump#func_5) @bump#func_5 {
        failed(y_18) -> failed9(y_18)
    }
failed9(z_19: Fault):
    end fault(z_19)
ok10():
    t_7: Empty+int = load member.script.Plain.count(self_1)
    case t_7 {
        Empty() -> bad6()
        Full(o_17) -> got2(o_17)
    }
bad11():
    ask rt.fail.BindingTerminated(bump#func_1) @bump#func_1 {
        failed(y_21) -> failed12(y_21)
    }
failed12(z_22: Fault):
    end fault(z_22)
ok13():
    old_6: Empty+int = swap member.script.Plain.count(self_1, Full(t_5))
    ok_20: bool = check @rt.binding_live.script.Plain(self_1)
    case ok_20 {
        false() -> bad8()
        true() -> ok10()
    }
bad14():
    ask rt.fail.SlotEmpty(bump#func_2) @bump#func_2 {
        failed(y_24) -> failed15(y_24)
    }
failed15(z_25: Fault):
    end fault(z_25)
bad16():
    ask rt.fail.BindingTerminated(bump#func_2) @bump#func_2 {
        failed(y_27) -> failed17(y_27)
    }
failed17(z_28: Fault):
    end fault(z_28)
ok18():
    t_3: Empty+int = load member.script.Plain.count(self_1)
    case t_3 {
        Empty() -> bad14()
        Full(o_26) -> got1(o_26)
    }
}

script.Plain.twice(Ctx, Unowned[script.Plain]) -> (int) {
start0(ctx_0: Ctx, self_1: Unowned[script.Plain]):
    t_2: Empty+bool = load rt.binding_live.script.Plain(self_1)
    case t_2 {
        Empty() -> bad15()
        Full(o_23) -> got2(o_23)
    }
out1(r_24: int):
    t_25: Empty+bool = load rt.binding_live.script.Plain(self_1)
    case t_25 {
        Empty() -> bad31()
        Full(o_46) -> got18(o_46)
    }
got2(z_3: bool):
    case z_3 {
        false() -> false3()
        true() -> true5()
    }
false3():
    ask rt.fail.BindingTerminated(twice#func_4) @twice#func_4 {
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
    ask rt.fail.CallDepth(twice#func_4) @twice#func_4 {
        failed(y_18) -> failed13(y_18)
    }
failed13(z_19: Fault):
    end fault(z_19)
ok14():
    call script.Plain.bump(ctx_0, self_1, 1) @twice#func_4 {
        ok(y_6) -> ok6(y_6)
        fault(y_14) -> fault10(y_14)
        stop(y_16) -> stop11(y_16)
    }
bad15():
    ask rt.fail.BindingTerminated(twice#func_4) @twice#func_4 {
        failed(y_21) -> failed16(y_21)
    }
failed16(z_22: Fault):
    end fault(z_22)
out17(r_47: int):
    case ctx_0 {
        sync(i_52) -> go34()
        run(t_53) -> chk35(t_53)
    }
got18(z_26: bool):
    case z_26 {
        false() -> false19()
        true() -> true21()
    }
false19():
    ask rt.fail.BindingTerminated(twice#func_9) @twice#func_9 {
        failed(y_27) -> failed20(y_27)
    }
failed20(z_28: Fault):
    end fault(z_28)
true21():
    ok_43: bool = check depthOk(@rt.depth())
    case ok_43 {
        false() -> bad28()
        true() -> ok30()
    }
ok22(z_30: int):
    case ctx_0 {
        sync(i_35) -> go24()
        run(t_36) -> chk25(t_36)
    }
halt23(z_31: Reason):
    end stop(z_31)
go24():
    jump out17(z_30)
chk25(z_32: &Task):
    plan_33: Empty+Reason = load rt.task_plan(z_32)
    case plan_33 {
        Empty() -> go24()
        Full(r_34) -> halt23(r_34)
    }
fault26(z_38: Fault):
    end fault(z_38)
stop27(z_40: Reason):
    end stop(z_40)
bad28():
    ask rt.fail.CallDepth(twice#func_9) @twice#func_9 {
        failed(y_41) -> failed29(y_41)
    }
failed29(z_42: Fault):
    end fault(z_42)
ok30():
    call script.Plain.bump(ctx_0, self_1, 1) @twice#func_9 {
        ok(y_29) -> ok22(y_29)
        fault(y_37) -> fault26(y_37)
        stop(y_39) -> stop27(y_39)
    }
bad31():
    ask rt.fail.BindingTerminated(twice#func_9) @twice#func_9 {
        failed(y_44) -> failed32(y_44)
    }
failed32(z_45: Fault):
    end fault(z_45)
halt33(z_48: Reason):
    end stop(z_48)
go34():
    end ok(r_47)
chk35(z_49: &Task):
    plan_50: Empty+Reason = load rt.task_plan(z_49)
    case plan_50 {
        Empty() -> go34()
        Full(r_51) -> halt33(r_51)
    }
}
