type Object = class
type Node = class extends Object
type script.计数器 = class extends Node bound
type Task[R] = class
storage member.script.计数器.次数(script.计数器): int shared pre @rt.binding_live.script.计数器(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.计数器(script.计数器): bool ro shared empty BindingTerminated
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.计数器.var.次数(Ctx, script.计数器) -> (int) delta 1 { ok fault stop }
contract script.计数器.class.attach(Ctx, script.计数器) -> () ctx sync final { ok fault }
contract script.计数器.加一(Ctx, script.计数器, int) -> (int) delta 1 { ok fault stop }
block script.计数器.var.次数 halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.计数器.var.次数 go2 uses [ctx_0, self_1]
block script.计数器.var.次数 chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.计数器.class.attach ok1 uses [ctx_0, self_1]
block script.计数器.class.attach bad2 uses [ctx_0, self_1, z_3]
block script.计数器.class.attach ok4 uses [ctx_0, self_1, z_3] facts [@rt.binding_live.script.计数器(self_1)]
block script.计数器.class.attach bad6 uses [ctx_0, self_1]
block script.计数器.class.attach ok8 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.计数器.加一 got1 uses [ctx_0, self_1, 步长_0_2]
block script.计数器.加一 got2 uses [ctx_0, self_1, 步长_0_2]
block script.计数器.加一 halt3 uses [ctx_0] facts [isRun(ctx_0)]
block script.计数器.加一 go4 uses [ctx_0, self_1, 步长_0_2, z_8]
block script.计数器.加一 chk5 uses [ctx_0, self_1, 步长_0_2, z_8] facts [isRun(ctx_0)]
block script.计数器.加一 bad6 uses [ctx_0, self_1, 步长_0_2]
block script.计数器.加一 bad8 uses [ctx_0, self_1, 步长_0_2]
block script.计数器.加一 ok10 uses [ctx_0, self_1, 步长_0_2] facts [@rt.binding_live.script.计数器(self_1)]
block script.计数器.加一 bad11 uses [ctx_0, self_1, 步长_0_2, t_5]
block script.计数器.加一 ok13 uses [ctx_0, self_1, 步长_0_2, t_5] facts [@rt.binding_live.script.计数器(self_1)]
block script.计数器.加一 bad14 uses [ctx_0, self_1, 步长_0_2]
block script.计数器.加一 bad16 uses [ctx_0, self_1, 步长_0_2]
block script.计数器.加一 ok18 uses [ctx_0, self_1, 步长_0_2] facts [@rt.binding_live.script.计数器(self_1)]

script.计数器.var.次数(Ctx, script.计数器) -> (int) {
start0(ctx_0: Ctx, self_1: script.计数器):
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

script.计数器.class.attach(Ctx, script.计数器) -> () {
start0(ctx_0: Ctx, self_1: script.计数器):
    ok_12: bool = check depthOk(@rt.depth())
    case ok_12 {
        false() -> bad6()
        true() -> ok8()
    }
ok1(z_3: int):
    ok_7: bool = check @rt.binding_live.script.计数器(self_1)
    case ok_7 {
        false() -> bad2()
        true() -> ok4()
    }
bad2():
    ask rt.fail.BindingTerminated(次数#init_0) @次数#init_0 {
        failed(y_5) -> failed3(y_5)
    }
failed3(z_6: Fault):
    end fault(z_6)
ok4():
    old_4: Empty+int = swap member.script.计数器.次数(self_1, Full(z_3))
    end ok()
fault5(z_9: Fault):
    end fault(z_9)
bad6():
    ask rt.fail.CallDepth(次数#init_0) @次数#init_0 {
        failed(y_10) -> failed7(y_10)
    }
failed7(z_11: Fault):
    end fault(z_11)
ok8():
    call script.计数器.var.次数(ctx_0, self_1) @次数#init_0 {
        ok(y_2) -> ok1(y_2)
        fault(y_8) -> fault5(y_8)
    }
}

script.计数器.加一(Ctx, script.计数器, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.计数器, 步长_0_2: int):
    ok_29: bool = check @rt.binding_live.script.计数器(self_1)
    case ok_29 {
        false() -> bad16()
        true() -> ok18()
    }
got1(z_4: int):
    t_5: int = pure addInt(z_4, 步长_0_2)
    ok_23: bool = check @rt.binding_live.script.计数器(self_1)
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
    ask rt.fail.SlotEmpty(加一#func_5) @加一#func_5 {
        failed(y_15) -> failed7(y_15)
    }
failed7(z_16: Fault):
    end fault(z_16)
bad8():
    ask rt.fail.BindingTerminated(加一#func_5) @加一#func_5 {
        failed(y_18) -> failed9(y_18)
    }
failed9(z_19: Fault):
    end fault(z_19)
ok10():
    t_7: Empty+int = load member.script.计数器.次数(self_1)
    case t_7 {
        Empty() -> bad6()
        Full(o_17) -> got2(o_17)
    }
bad11():
    ask rt.fail.BindingTerminated(加一#func_1) @加一#func_1 {
        failed(y_21) -> failed12(y_21)
    }
failed12(z_22: Fault):
    end fault(z_22)
ok13():
    old_6: Empty+int = swap member.script.计数器.次数(self_1, Full(t_5))
    ok_20: bool = check @rt.binding_live.script.计数器(self_1)
    case ok_20 {
        false() -> bad8()
        true() -> ok10()
    }
bad14():
    ask rt.fail.SlotEmpty(加一#func_2) @加一#func_2 {
        failed(y_24) -> failed15(y_24)
    }
failed15(z_25: Fault):
    end fault(z_25)
bad16():
    ask rt.fail.BindingTerminated(加一#func_2) @加一#func_2 {
        failed(y_27) -> failed17(y_27)
    }
failed17(z_28: Fault):
    end fault(z_28)
ok18():
    t_3: Empty+int = load member.script.计数器.次数(self_1)
    case t_3 {
        Empty() -> bad14()
        Full(o_26) -> got1(o_26)
    }
}
