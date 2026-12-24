type Object = class
type MainLoop = class extends Object
type Node = class extends Object
type SceneTree = class extends MainLoop
type script.EngineCalls = class extends Node bound
type Task[R] = class
storage rt.object_alive(Object): bool ro shared
storage rt.task_plan(Task): Reason ro shared
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request engine.call.Node.get_tree(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(SceneTree) null(Fault) fault }
request engine.call.Node.is_inside_tree(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(bool) }
request engine.call.Node.queue_free(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok() }
request engine.call.SceneTree.get_frame(SceneTree) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(int) }
contract script.EngineCalls.class.attach(Ctx, script.EngineCalls) -> () ctx sync final { ok fault }
contract script.EngineCalls.frame(Ctx, script.EngineCalls) -> (int) delta 1 { ok fault stop }
contract script.EngineCalls.ready_now(Ctx, script.EngineCalls) -> (bool) delta 1 { ok fault stop }
block script.EngineCalls.frame ok1 uses [ctx_0, self_1]
block script.EngineCalls.frame halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.EngineCalls.frame ok3 uses [ctx_0, self_1]
block script.EngineCalls.frame halt4 uses [ctx_0] facts [isRun(ctx_0)]
block script.EngineCalls.frame halt5 uses [ctx_0] facts [isRun(ctx_0)]
block script.EngineCalls.frame go6 uses [ctx_0, self_1, z_7]
block script.EngineCalls.frame chk7 uses [ctx_0, self_1, z_7] facts [isRun(ctx_0)]
block script.EngineCalls.frame go8 uses [ctx_0, self_1, z_7]
block script.EngineCalls.frame chk9 uses [ctx_0, self_1, z_7] facts [isRun(ctx_0)]
block script.EngineCalls.frame bad10 uses [ctx_0, self_1, z_4]
block script.EngineCalls.frame ok12 uses [ctx_0, self_1, z_4] facts [@rt.object_alive(z_4)]
block script.EngineCalls.frame go13 uses [ctx_0, self_1, z_4]
block script.EngineCalls.frame chk14 uses [ctx_0, self_1, z_4] facts [isRun(ctx_0)]
block script.EngineCalls.frame bad16 uses [ctx_0, self_1, t_2]
block script.EngineCalls.frame ok18 uses [ctx_0, self_1, t_2] facts [@rt.object_alive(t_2)]
block script.EngineCalls.ready_now out1 uses [ctx_0, self_1]
block script.EngineCalls.ready_now next_2 uses [ctx_0, self_1]
block script.EngineCalls.ready_now ok4 uses [ctx_0, self_1]
block script.EngineCalls.ready_now halt5 uses [ctx_0] facts [isRun(ctx_0)]
block script.EngineCalls.ready_now false6 uses [ctx_0, self_1]
block script.EngineCalls.ready_now true7 uses [ctx_0, self_1]
block script.EngineCalls.ready_now ok8 uses [ctx_0, self_1]
block script.EngineCalls.ready_now halt9 uses [ctx_0] facts [isRun(ctx_0)]
block script.EngineCalls.ready_now halt10 uses [ctx_0] facts [isRun(ctx_0)]
block script.EngineCalls.ready_now go11 uses [ctx_0, self_1]
block script.EngineCalls.ready_now chk12 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.EngineCalls.ready_now go13 uses [ctx_0, self_1]
block script.EngineCalls.ready_now chk14 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.EngineCalls.ready_now bad15 uses [ctx_0, self_1, t_6]
block script.EngineCalls.ready_now ok17 uses [ctx_0, self_1, t_6] facts [@rt.object_alive(t_6)]
block script.EngineCalls.ready_now go18 uses [ctx_0, self_1, z_4]
block script.EngineCalls.ready_now chk19 uses [ctx_0, self_1, z_4] facts [isRun(ctx_0)]
block script.EngineCalls.ready_now bad20 uses [ctx_0, self_1, t_2]
block script.EngineCalls.ready_now ok22 uses [ctx_0, self_1, t_2] facts [@rt.object_alive(t_2)]
block script.EngineCalls.ready_now halt23 uses [ctx_0] facts [isRun(ctx_0)]
block script.EngineCalls.ready_now go24 uses [ctx_0, self_1]
block script.EngineCalls.ready_now chk25 uses [ctx_0, self_1] facts [isRun(ctx_0)]

script.EngineCalls.class.attach(Ctx, script.EngineCalls) -> () {
start0(ctx_0: Ctx, self_1: script.EngineCalls):
    end ok()
}

script.EngineCalls.frame(Ctx, script.EngineCalls) -> (int) {
start0(ctx_0: Ctx, self_1: script.EngineCalls):
    t_2: Node = pure view(self_1)
    ok_32: bool = check @rt.object_alive(t_2)
    case ok_32 {
        false() -> bad16()
        true() -> ok18()
    }
ok1(z_4: SceneTree):
    case ctx_0 {
        sync(i_26) -> go13()
        run(t_27) -> chk14(t_27)
    }
halt2(z_5: Reason):
    end stop(z_5)
ok3(z_7: int):
    case ctx_0 {
        sync(i_18) -> go8()
        run(t_19) -> chk9(t_19)
    }
halt4(z_8: Reason):
    end stop(z_8)
halt5(z_9: Reason):
    end stop(z_9)
go6():
    end ok(z_7)
chk7(z_10: &Task):
    plan_11: Empty+Reason = load rt.task_plan(z_10)
    case plan_11 {
        Empty() -> go6()
        Full(r_12) -> halt5(r_12)
    }
go8():
    case ctx_0 {
        sync(i_13) -> go6()
        run(t_14) -> chk7(t_14)
    }
chk9(z_15: &Task):
    plan_16: Empty+Reason = load rt.task_plan(z_15)
    case plan_16 {
        Empty() -> go8()
        Full(r_17) -> halt4(r_17)
    }
bad10():
    ask rt.fail.ObjectFreed(frame#func_6) @frame#func_6 {
        failed(y_20) -> failed11(y_20)
    }
failed11(z_21: Fault):
    end fault(z_21)
ok12():
    ask engine.call.SceneTree.get_frame(z_4) @frame#func_6 {
        ok(y_6) -> ok3(y_6)
    }
go13():
    ok_22: bool = check @rt.object_alive(z_4)
    case ok_22 {
        false() -> bad10()
        true() -> ok12()
    }
chk14(z_23: &Task):
    plan_24: Empty+Reason = load rt.task_plan(z_23)
    case plan_24 {
        Empty() -> go13()
        Full(r_25) -> halt2(r_25)
    }
null15(z_29: Fault):
    end fault(z_29)
bad16():
    ask rt.fail.ObjectFreed(frame#func_4) @frame#func_4 {
        failed(y_30) -> failed17(y_30)
    }
failed17(z_31: Fault):
    end fault(z_31)
ok18():
    ask engine.call.Node.get_tree(t_2) @frame#func_4 {
        ok(y_3) -> ok1(y_3)
        null(y_28) -> null15(y_28)
    }
}

script.EngineCalls.ready_now(Ctx, script.EngineCalls) -> (bool) {
start0(ctx_0: Ctx, self_1: script.EngineCalls):
    t_2: Node = pure view(self_1)
    ok_29: bool = check @rt.object_alive(t_2)
    case ok_29 {
        false() -> bad20()
        true() -> ok22()
    }
out1():
    case ctx_0 {
        sync(i_34) -> go24()
        run(t_35) -> chk25(t_35)
    }
next_2():
    jump out1()
out3():
    jump out3()
ok4(z_4: bool):
    case ctx_0 {
        sync(i_25) -> go18()
        run(t_26) -> chk19(t_26)
    }
halt5(z_5: Reason):
    end stop(z_5)
false6():
    jump next_2()
true7():
    t_6: Node = pure view(self_1)
    ok_21: bool = check @rt.object_alive(t_6)
    case ok_21 {
        false() -> bad15()
        true() -> ok17()
    }
ok8():
    case ctx_0 {
        sync(i_17) -> go13()
        run(t_18) -> chk14(t_18)
    }
halt9(z_7: Reason):
    end stop(z_7)
halt10(z_8: Reason):
    end stop(z_8)
go11():
    end ok(true)
chk12(z_9: &Task):
    plan_10: Empty+Reason = load rt.task_plan(z_9)
    case plan_10 {
        Empty() -> go11()
        Full(r_11) -> halt10(r_11)
    }
go13():
    case ctx_0 {
        sync(i_12) -> go11()
        run(t_13) -> chk12(t_13)
    }
chk14(z_14: &Task):
    plan_15: Empty+Reason = load rt.task_plan(z_14)
    case plan_15 {
        Empty() -> go13()
        Full(r_16) -> halt9(r_16)
    }
bad15():
    ask rt.fail.ObjectFreed(ready_now#func_10) @ready_now#func_10 {
        failed(y_19) -> failed16(y_19)
    }
failed16(z_20: Fault):
    end fault(z_20)
ok17():
    ask engine.call.Node.queue_free(t_6) @ready_now#func_10 {
        ok() -> ok8()
    }
go18():
    case z_4 {
        false() -> false6()
        true() -> true7()
    }
chk19(z_22: &Task):
    plan_23: Empty+Reason = load rt.task_plan(z_22)
    case plan_23 {
        Empty() -> go18()
        Full(r_24) -> halt5(r_24)
    }
bad20():
    ask rt.fail.ObjectFreed(ready_now#func_5) @ready_now#func_5 {
        failed(y_27) -> failed21(y_27)
    }
failed21(z_28: Fault):
    end fault(z_28)
ok22():
    ask engine.call.Node.is_inside_tree(t_2) @ready_now#func_5 {
        ok(y_3) -> ok4(y_3)
    }
halt23(z_30: Reason):
    end stop(z_30)
go24():
    end ok(false)
chk25(z_31: &Task):
    plan_32: Empty+Reason = load rt.task_plan(z_31)
    case plan_32 {
        Empty() -> go24()
        Full(r_33) -> halt23(r_33)
    }
}
