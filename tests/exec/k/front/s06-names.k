type Object = class
type Node = class extends Object
type script.in.res_3a_2f_2ftest_2epet = class extends Node
type Task[R] = class
storage member.script.in.res_3a_2f_2ftest_2epet.new(script.in.res_3a_2f_2ftest_2epet): int shared pre @rt.binding_live(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live(Object): bool ro shared
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.in.res_3a_2f_2ftest_2epet.var.new(Ctx, script.in.res_3a_2f_2ftest_2epet) -> (int) delta 1 { ok fault stop }
contract script.in.res_3a_2f_2ftest_2epet.class.new(Ctx, script.in.res_3a_2f_2ftest_2epet) -> () ctx sync final { ok fault }
contract script.in.res_3a_2f_2ftest_2epet.create(Ctx, script.in.res_3a_2f_2ftest_2epet) -> (int) delta 1 { ok fault stop }
contract script.in.res_3a_2f_2ftest_2epet._ready(Ctx, script.in.res_3a_2f_2ftest_2epet) -> () delta 1 { ok fault stop }
contract script.in.res_3a_2f_2ftest_2epet.extends._ready(Ctx, script.in.res_3a_2f_2ftest_2epet) -> () ctx sync final { ok fault }
block script.in.res_3a_2f_2ftest_2epet.var.new halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet.var.new go2 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet.var.new chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet.class.new ok1 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet.class.new bad2 uses [ctx_0, self_1, z_3]
block script.in.res_3a_2f_2ftest_2epet.class.new ok4 uses [ctx_0, self_1, z_3] facts [@rt.binding_live(self_1)]
block script.in.res_3a_2f_2ftest_2epet.class.new bad6 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet.class.new ok8 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.in.res_3a_2f_2ftest_2epet.create got1 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet.create halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet.create go3 uses [ctx_0, self_1, z_3, t_4]
block script.in.res_3a_2f_2ftest_2epet.create chk4 uses [ctx_0, self_1, z_3, t_4] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet.create bad5 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet.create bad7 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet.create ok9 uses [ctx_0, self_1] facts [@rt.binding_live(self_1)]
block script.in.res_3a_2f_2ftest_2epet._ready ok1 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet._ready halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet._ready halt3 uses [ctx_0] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet._ready go4 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet._ready chk5 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet._ready bad6 uses [ctx_0, self_1, z_3]
block script.in.res_3a_2f_2ftest_2epet._ready ok8 uses [ctx_0, self_1, z_3] facts [@rt.binding_live(self_1)]
block script.in.res_3a_2f_2ftest_2epet._ready go9 uses [ctx_0, self_1, z_3]
block script.in.res_3a_2f_2ftest_2epet._ready chk10 uses [ctx_0, self_1, z_3] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet._ready stop12 uses [ctx_0] facts [isRun(ctx_0)]
block script.in.res_3a_2f_2ftest_2epet._ready bad13 uses [ctx_0, self_1]
block script.in.res_3a_2f_2ftest_2epet._ready ok15 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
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

script.in.res_3a_2f_2ftest_2epet.class.new(Ctx, script.in.res_3a_2f_2ftest_2epet) -> () {
start0(ctx_0: Ctx, self_1: script.in.res_3a_2f_2ftest_2epet):
    ok_12: bool = check depthOk(@rt.depth())
    case ok_12 {
        false() -> bad6()
        true() -> ok8()
    }
ok1(z_3: int):
    ok_7: bool = check @rt.binding_live(self_1)
    case ok_7 {
        false() -> bad2()
        true() -> ok4()
    }
bad2():
    ask rt.fail.BindingTerminated(L0_0_1) @L0_0_1 {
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
    ask rt.fail.CallDepth(L0_0_1) @L0_0_1 {
        failed(y_10) -> failed7(y_10)
    }
failed7(z_11: Fault):
    end fault(z_11)
ok8():
    call script.in.res_3a_2f_2ftest_2epet.var.new(ctx_0, self_1) @L0_0_1 {
        ok(y_2) -> ok1(y_2)
        fault(y_8) -> fault5(y_8)
    }
}

script.in.res_3a_2f_2ftest_2epet.create(Ctx, script.in.res_3a_2f_2ftest_2epet) -> (int) {
start0(ctx_0: Ctx, self_1: script.in.res_3a_2f_2ftest_2epet):
    ok_16: bool = check @rt.binding_live(self_1)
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
    ask rt.fail.SlotEmpty(L0_6_7) @L0_6_7 {
        failed(y_11) -> failed6(y_11)
    }
failed6(z_12: Fault):
    end fault(z_12)
bad7():
    ask rt.fail.BindingTerminated(L0_6_7) @L0_6_7 {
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
    ok_26: bool = check depthOk(@rt.depth())
    case ok_26 {
        false() -> bad13()
        true() -> ok15()
    }
ok1(z_3: int):
    case ctx_0 {
        sync(i_18) -> go9()
        run(t_19) -> chk10(t_19)
    }
halt2(z_4: Reason):
    end stop(z_4)
halt3(z_6: Reason):
    end stop(z_6)
go4():
    end ok()
chk5(z_7: &Task):
    plan_8: Empty+Reason = load rt.task_plan(z_7)
    case plan_8 {
        Empty() -> go4()
        Full(r_9) -> halt3(r_9)
    }
bad6():
    ask rt.fail.BindingTerminated(L0_2_7) @L0_2_7 {
        failed(y_12) -> failed7(y_12)
    }
failed7(z_13: Fault):
    end fault(z_13)
ok8():
    old_5: Empty+int = swap member.script.in.res_3a_2f_2ftest_2epet.new(self_1, Full(z_3))
    case ctx_0 {
        sync(i_10) -> go4()
        run(t_11) -> chk5(t_11)
    }
go9():
    ok_14: bool = check @rt.binding_live(self_1)
    case ok_14 {
        false() -> bad6()
        true() -> ok8()
    }
chk10(z_15: &Task):
    plan_16: Empty+Reason = load rt.task_plan(z_15)
    case plan_16 {
        Empty() -> go9()
        Full(r_17) -> halt2(r_17)
    }
fault11(z_21: Fault):
    end fault(z_21)
stop12(z_23: Reason):
    end stop(z_23)
bad13():
    ask rt.fail.CallDepth(L0_4_7) @L0_4_7 {
        failed(y_24) -> failed14(y_24)
    }
failed14(z_25: Fault):
    end fault(z_25)
ok15():
    call script.in.res_3a_2f_2ftest_2epet.create(ctx_0, self_1) @L0_4_7 {
        ok(y_2) -> ok1(y_2)
        fault(y_20) -> fault11(y_20)
        stop(y_22) -> stop12(y_22)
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
