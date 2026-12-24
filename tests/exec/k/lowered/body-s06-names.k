type Object = class
type Node = class extends Object
type script.in.res_3a_2f_2ftest_2epet = class extends Node bound
type Task[R] = class
storage member.script.in.res_3a_2f_2ftest_2epet.new(script.in.res_3a_2f_2ftest_2epet): int shared pre @rt.binding_live.script.in.res_3a_2f_2ftest_2epet(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.in.res_3a_2f_2ftest_2epet(script.in.res_3a_2f_2ftest_2epet): bool ro shared empty BindingTerminated
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.in.res_3a_2f_2ftest_2epet.var.new(Ctx, script.in.res_3a_2f_2ftest_2epet) -> (int) delta 1 { ok fault stop }
contract script.in.res_3a_2f_2ftest_2epet.class.attach(Ctx, script.in.res_3a_2f_2ftest_2epet) -> () ctx sync final { ok fault }
contract script.in.res_3a_2f_2ftest_2epet.create(Ctx, script.in.res_3a_2f_2ftest_2epet) -> (int) delta 1 { ok fault stop }
contract script.in.res_3a_2f_2ftest_2epet._ready(Ctx, script.in.res_3a_2f_2ftest_2epet) -> () delta 1 { ok fault stop }
contract script.in.res_3a_2f_2ftest_2epet.words(Ctx, script.in.res_3a_2f_2ftest_2epet, int, int, int, int, int, int, int, int, int, int) -> (int) delta 1 { ok fault stop }
contract script.in.res_3a_2f_2ftest_2epet.extends._ready(Ctx, script.in.res_3a_2f_2ftest_2epet) -> () ctx sync final { ok fault }
block script.in.res_3a_2f_2ftest_2epet.var.new halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet.var.new go2 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet.var.new chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet.class.attach ok1 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet.class.attach bad2 uses [ctx_0, self_1, z_3]
block script.in.res_3a_2f_2ftest_2epet.class.attach ok4 uses [ctx_0, self_1, z_3] facts [@rt.binding_live.script.in.res_3a_2f_2ftest_2epet(self_1)]
block script.in.res_3a_2f_2ftest_2epet.class.attach bad6 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet.class.attach ok8 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.in.res_3a_2f_2ftest_2epet.create got1 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet.create halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet.create go3 uses [ctx_0, self_1, z_3, t_4]
block script.in.res_3a_2f_2ftest_2epet.create chk4 uses [ctx_0, self_1, z_3, t_4] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet.create bad5 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet.create bad7 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet.create ok9 uses [ctx_0, self_1] facts [@rt.binding_live.script.in.res_3a_2f_2ftest_2epet(self_1)]
block script.in.res_3a_2f_2ftest_2epet._ready out1 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet._ready got2 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet._ready false3 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet._ready true5 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet._ready ok6 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet._ready halt7 uses [ctx_0] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet._ready go8 uses [ctx_0, self_1, z_7]
block script.in.res_3a_2f_2ftest_2epet._ready chk9 uses [ctx_0, self_1, z_7] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet._ready stop11 uses [ctx_0] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet._ready bad12 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet._ready ok14 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.in.res_3a_2f_2ftest_2epet._ready bad15 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet._ready halt17 uses [ctx_0] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet._ready go18 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet._ready chk19 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet._ready bad20 uses [ctx_0, self_1, r_24]
block script.in.res_3a_2f_2ftest_2epet._ready ok22 uses [ctx_0, self_1, r_24] facts [@rt.binding_live.script.in.res_3a_2f_2ftest_2epet(self_1)]
block script.in.res_3a_2f_2ftest_2epet.words halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet.words go2 uses [ctx_0, self_1, seq_0_2, values_0_3, scope_0_4, op_0_5, join_0_6, case_0_7, let_0_8, fail_0_9, jump_0_10, ctx_0_11, t_20]
block script.in.res_3a_2f_2ftest_2epet.words chk3 uses [ctx_0, self_1, seq_0_2, values_0_3, scope_0_4, op_0_5, join_0_6, case_0_7, let_0_8, fail_0_9, jump_0_10, ctx_0_11, t_20] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet.extends._ready ok1 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet.extends._ready bad3 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet.extends._ready ok5 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]

script.in.res_3a_2f_2ftest_2epet.var.new(Ctx, script.in.res_3a_2f_2ftest_2epet) -> (int) {
start0(ctx_0: Ctx, self_1: script.in.res_3a_2f_2ftest_2epet):
    case ctx_0 {
        sync(i_6) -> go2()
        run(t_7) -> chk3(t_7)
    }
halt1(z_2: Reason):
    end stop(z_2)
go2():
    end ok(1)
chk3(z_3: &Task):
    plan_4: Empty+Reason = load rt.task_plan(z_3)
    case plan_4 {
        Empty() -> go2()
        Full(r_5) -> halt1(r_5)
    }
}

script.in.res_3a_2f_2ftest_2epet.class.attach(Ctx, script.in.res_3a_2f_2ftest_2epet) -> () {
start0(ctx_0: Ctx, self_1: script.in.res_3a_2f_2ftest_2epet):
    ok_12: bool = check depthOk(@rt.depth())
    case ok_12 {
        false() -> bad6()
        true() -> ok8()
    }
ok1(z_3: int):
    ok_7: bool = check @rt.binding_live.script.in.res_3a_2f_2ftest_2epet(self_1)
    case ok_7 {
        false() -> bad2()
        true() -> ok4()
    }
bad2():
    ask rt.fail.BindingTerminated(new#init_0) @new#init_0 {
        failed(y_5) -> failed3(y_5)
    }
failed3(z_6: Fault):
    end fault(z_6)
ok4():
    old_4: Empty+int = swap member.script.in.res_3a_2f_2ftest_2epet.new(self_1, Full(z_3))
    end ok()
fault5(z_9: Fault):
    end fault(z_9)
bad6():
    ask rt.fail.CallDepth(new#init_0) @new#init_0 {
        failed(y_10) -> failed7(y_10)
    }
failed7(z_11: Fault):
    end fault(z_11)
ok8():
    call script.in.res_3a_2f_2ftest_2epet.var.new(ctx_0, self_1) @new#init_0 {
        ok(y_2) -> ok1(y_2)
        fault(y_8) -> fault5(y_8)
    }
}

script.in.res_3a_2f_2ftest_2epet.create(Ctx, script.in.res_3a_2f_2ftest_2epet) -> (int) {
start0(ctx_0: Ctx, self_1: script.in.res_3a_2f_2ftest_2epet):
    ok_16: bool = check @rt.binding_live.script.in.res_3a_2f_2ftest_2epet(self_1)
    case ok_16 {
        false() -> bad7()
        true() -> ok9()
    }
got1(z_3: int):
    t_4: int = pure addInt(z_3, 1)
    case ctx_0 {
        sync(i_9) -> go3()
        run(t_10) -> chk4(t_10)
    }
halt2(z_5: Reason):
    end stop(z_5)
go3():
    end ok(t_4)
chk4(z_6: &Task):
    plan_7: Empty+Reason = load rt.task_plan(z_6)
    case plan_7 {
        Empty() -> go3()
        Full(r_8) -> halt2(r_8)
    }
bad5():
    ask rt.fail.SlotEmpty(create#func_2) @create#func_2 {
        failed(y_11) -> failed6(y_11)
    }
failed6(z_12: Fault):
    end fault(z_12)
bad7():
    ask rt.fail.BindingTerminated(create#func_2) @create#func_2 {
        failed(y_14) -> failed8(y_14)
    }
failed8(z_15: Fault):
    end fault(z_15)
ok9():
    t_2: Empty+int = load member.script.in.res_3a_2f_2ftest_2epet.new(self_1)
    case t_2 {
        Empty() -> bad5()
        Full(o_13) -> got1(o_13)
    }
}

script.in.res_3a_2f_2ftest_2epet._ready(Ctx, script.in.res_3a_2f_2ftest_2epet) -> () {
start0(ctx_0: Ctx, self_1: script.in.res_3a_2f_2ftest_2epet):
    t_2: Empty+bool = load rt.binding_live.script.in.res_3a_2f_2ftest_2epet(self_1)
    case t_2 {
        Empty() -> bad15()
        Full(o_23) -> got2(o_23)
    }
out1(r_24: int):
    ok_34: bool = check @rt.binding_live.script.in.res_3a_2f_2ftest_2epet(self_1)
    case ok_34 {
        false() -> bad20()
        true() -> ok22()
    }
got2(z_3: bool):
    case z_3 {
        false() -> false3()
        true() -> true5()
    }
false3():
    ask rt.fail.BindingTerminated(_ready#func_5) @_ready#func_5 {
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
    ask rt.fail.CallDepth(_ready#func_5) @_ready#func_5 {
        failed(y_18) -> failed13(y_18)
    }
failed13(z_19: Fault):
    end fault(z_19)
ok14():
    call script.in.res_3a_2f_2ftest_2epet.create(ctx_0, self_1) @_ready#func_5 {
        ok(y_6) -> ok6(y_6)
        fault(y_14) -> fault10(y_14)
        stop(y_16) -> stop11(y_16)
    }
bad15():
    ask rt.fail.BindingTerminated(_ready#func_5) @_ready#func_5 {
        failed(y_21) -> failed16(y_21)
    }
failed16(z_22: Fault):
    end fault(z_22)
halt17(z_26: Reason):
    end stop(z_26)
go18():
    end ok()
chk19(z_27: &Task):
    plan_28: Empty+Reason = load rt.task_plan(z_27)
    case plan_28 {
        Empty() -> go18()
        Full(r_29) -> halt17(r_29)
    }
bad20():
    ask rt.fail.BindingTerminated(_ready#func_1) @_ready#func_1 {
        failed(y_32) -> failed21(y_32)
    }
failed21(z_33: Fault):
    end fault(z_33)
ok22():
    old_25: Empty+int = swap member.script.in.res_3a_2f_2ftest_2epet.new(self_1, Full(r_24))
    case ctx_0 {
        sync(i_30) -> go18()
        run(t_31) -> chk19(t_31)
    }
}

script.in.res_3a_2f_2ftest_2epet.words(Ctx, script.in.res_3a_2f_2ftest_2epet, int, int, int, int, int, int, int, int, int, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.in.res_3a_2f_2ftest_2epet, seq_0_2: int, values_0_3: int, scope_0_4: int, op_0_5: int, join_0_6: int, case_0_7: int, let_0_8: int, fail_0_9: int, jump_0_10: int, ctx_0_11: int):
    t_12: int = pure addInt(seq_0_2, values_0_3)
    t_13: int = pure addInt(t_12, scope_0_4)
    t_14: int = pure addInt(t_13, op_0_5)
    t_15: int = pure addInt(t_14, join_0_6)
    t_16: int = pure addInt(t_15, case_0_7)
    t_17: int = pure addInt(t_16, let_0_8)
    t_18: int = pure addInt(t_17, fail_0_9)
    t_19: int = pure addInt(t_18, jump_0_10)
    t_20: int = pure addInt(t_19, ctx_0_11)
    case ctx_0 {
        sync(i_25) -> go2()
        run(t_26) -> chk3(t_26)
    }
halt1(z_21: Reason):
    end stop(z_21)
go2():
    end ok(t_20)
chk3(z_22: &Task):
    plan_23: Empty+Reason = load rt.task_plan(z_22)
    case plan_23 {
        Empty() -> go2()
        Full(r_24) -> halt1(r_24)
    }
}

script.in.res_3a_2f_2ftest_2epet.extends._ready(Ctx, script.in.res_3a_2f_2ftest_2epet) -> () {
start0(ctx_0: Ctx, self_1: script.in.res_3a_2f_2ftest_2epet):
    ok_6: bool = check depthOk(@rt.depth())
    case ok_6 {
        false() -> bad3()
        true() -> ok5()
    }
ok1():
    end ok()
fault2(z_3: Fault):
    end fault(z_3)
bad3():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_4) -> failed4(y_4)
    }
failed4(z_5: Fault):
    end fault(z_5)
ok5():
    call script.in.res_3a_2f_2ftest_2epet._ready(ctx_0, self_1) @ℓ {
        ok() -> ok1()
        fault(y_2) -> fault2(y_2)
    }
}
