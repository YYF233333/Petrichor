type Object = class
type MainLoop = class extends Object
type Node = class extends Object
type SceneTree = class extends MainLoop
type script.Counter = class extends Node bound
type Task[R] = class
storage member.script.Counter.count(script.Counter): int shared pre @rt.binding_live.script.Counter(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Counter(script.Counter): bool ro shared empty BindingTerminated
storage rt.object_alive(Object): bool ro shared
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.IntDivByZero(Site) fails IntDivByZero { failed(Fault) fault }
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request rt.fail.SignalSourceGone(Site) fails SignalSourceGone { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request task.start.script.Counter.tick(Ctx, script.Counter) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.detach(Task, script.Counter) borrow [0, 1] { done() failed(Fault) fault }
request task.release(Task) take [0] yields releases { done() }
request value.drop[Object](Object) take [0] yields releases { done() }
request task.wait_signal.SceneTree.process_frame(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request engine.call.Node.get_tree(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(SceneTree) null(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Counter.var.count(Ctx, script.Counter) -> (int) delta 1 { ok fault stop }
contract script.Counter.class.attach(Ctx, script.Counter) -> () ctx sync final { ok fault }
contract script.Counter.step(Ctx, script.Counter, int) -> (int) delta 1 { ok fault stop }
contract script.Counter.tick(Ctx, script.Counter) -> () ctx run final { ok fault stop }
contract script.Counter._ready(Ctx, script.Counter) -> () delta 1 { ok fault stop }
contract script.Counter.extends._ready(Ctx, script.Counter) -> () ctx sync final { ok fault }
block script.Counter.var.count halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Counter.var.count go2 uses [ctx_0, self_1]
block script.Counter.var.count chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Counter.class.attach ok1 uses [ctx_0, self_1]
block script.Counter.class.attach bad2 uses [ctx_0, self_1, z_3]
block script.Counter.class.attach ok4 uses [ctx_0, self_1, z_3] facts [@rt.binding_live.script.Counter(self_1)]
block script.Counter.class.attach bad6 uses [ctx_0, self_1]
block script.Counter.class.attach ok8 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Counter.step out1 uses [ctx_0, self_1, n_0_2]
block script.Counter.step head_2 uses [ctx_0, self_1, n_0_2]
block script.Counter.step out3 uses [ctx_0, self_1, n_0_2, i_1_3, acc_1_4]
block script.Counter.step false4 uses [ctx_0, self_1, n_0_2, i_1_3, acc_1_4]
block script.Counter.step true5 uses [ctx_0, self_1, n_0_2, i_1_3, acc_1_4]
block script.Counter.step out6 uses [ctx_0, self_1, n_0_2, i_1_3, acc_1_4]
block script.Counter.step next_7 uses [ctx_0, self_1, n_0_2, i_1_3, acc_1_4]
block script.Counter.step false9 uses [ctx_0, self_1, n_0_2, i_1_3, acc_1_4]
block script.Counter.step true10 uses [ctx_0, self_1, n_0_2, i_1_3, acc_1_4]
block script.Counter.step got11 uses [ctx_0, self_1, n_0_2, r_15]
block script.Counter.step got12 uses [ctx_0, self_1, n_0_2, r_15]
block script.Counter.step halt13 uses [ctx_0] facts [isRun(ctx_0)]
block script.Counter.step go14 uses [ctx_0, self_1, n_0_2, r_15, z_21]
block script.Counter.step chk15 uses [ctx_0, self_1, n_0_2, r_15, z_21] facts [isRun(ctx_0)]
block script.Counter.step bad16 uses [ctx_0, self_1, n_0_2, r_15]
block script.Counter.step bad18 uses [ctx_0, self_1, n_0_2, r_15]
block script.Counter.step ok20 uses [ctx_0, self_1, n_0_2, r_15] facts [@rt.binding_live.script.Counter(self_1)]
block script.Counter.step bad21 uses [ctx_0, self_1, n_0_2, r_15, t_18]
block script.Counter.step ok23 uses [ctx_0, self_1, n_0_2, r_15, t_18] facts [@rt.binding_live.script.Counter(self_1)]
block script.Counter.step bad24 uses [ctx_0, self_1, n_0_2, r_15]
block script.Counter.step bad26 uses [ctx_0, self_1, n_0_2, r_15]
block script.Counter.step ok28 uses [ctx_0, self_1, n_0_2, r_15] facts [@rt.binding_live.script.Counter(self_1)]
block script.Counter.tick ok1 uses [ctx_0, self_1, t_2] facts [@rt.object_alive(t_2)]
block script.Counter.tick halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Counter.tick waiting3 uses [ctx_0, self_1, t_6]
block script.Counter.tick halt4 uses [t_6, ctx_0] facts [isRun(ctx_0)]
block script.Counter.tick woke5 uses [ctx_0, self_1, t_6]
block script.Counter.tick halt6 uses [t_6, ctx_0] facts [isRun(ctx_0)]
block script.Counter.tick rel7 uses [ctx_0, self_1, z_10]
block script.Counter.tick out8 uses [ctx_0, self_1]
block script.Counter.tick got9 uses [ctx_0, self_1]
block script.Counter.tick false10 uses [ctx_0, self_1]
block script.Counter.tick true12 uses [ctx_0, self_1]
block script.Counter.tick ok13 uses [ctx_0, self_1]
block script.Counter.tick halt14 uses [ctx_0] facts [isRun(ctx_0)]
block script.Counter.tick go15 uses [ctx_0, self_1, z_17]
block script.Counter.tick chk16 uses [ctx_0, self_1, z_17] facts [isRun(ctx_0)]
block script.Counter.tick stop18 uses [ctx_0] facts [isRun(ctx_0)]
block script.Counter.tick bad19 uses [ctx_0, self_1]
block script.Counter.tick ok21 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Counter.tick bad22 uses [ctx_0, self_1]
block script.Counter.tick halt24 uses [ctx_0] facts [isRun(ctx_0)]
block script.Counter.tick go25 uses [ctx_0, self_1]
block script.Counter.tick chk26 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Counter.tick go27 uses [ctx_0, self_1, t_6, z_10]
block script.Counter.tick chk28 uses [ctx_0, self_1, t_6, z_10] facts [isRun(ctx_0)]
block script.Counter.tick stopped29 uses [t_6]
block script.Counter.tick deep30 uses [ctx_0, self_1, t_6, z_8]
block script.Counter.tick failed31 uses [t_6]
block script.Counter.tick halt32 uses [t_6, ctx_0] facts [isRun(ctx_0)]
block script.Counter.tick go33 uses [ctx_0, self_1, t_6, z_8]
block script.Counter.tick chk34 uses [ctx_0, self_1, t_6, z_8] facts [isRun(ctx_0)]
block script.Counter.tick go35 uses [ctx_0, self_1, t_6, z_8]
block script.Counter.tick chk36 uses [ctx_0, self_1, t_6, z_8] facts [isRun(ctx_0)]
block script.Counter.tick failed37 uses [t_6]
block script.Counter.tick bad38 uses [ctx_0, self_1, t_6]
block script.Counter.tick failed39 uses [t_6]
block script.Counter.tick ok40 uses [ctx_0, self_1, t_6] facts [@rt.object_alive(t_6)]
block script.Counter.tick go41 uses [ctx_0, self_1, z_4]
block script.Counter.tick chk42 uses [ctx_0, self_1, z_4] facts [isRun(ctx_0)]
block script.Counter.tick bad44 uses [ctx_0, self_1, t_2]
block script.Counter.tick ok46 uses [ctx_0, self_1, t_2] facts [@rt.object_alive(t_2)]
block script.Counter._ready started1 uses [ctx_0, self_1]
block script.Counter._ready halt2 uses [z_3, ctx_0] facts [isRun(ctx_0)]
block script.Counter._ready rel3 uses [z_4, ctx_0] facts [isRun(ctx_0)]
block script.Counter._ready done4 uses [ctx_0, self_1, t_6]
block script.Counter._ready halt5 uses [t_6, ctx_0] facts [isRun(ctx_0)]
block script.Counter._ready rel6 uses [z_7, ctx_0] facts [isRun(ctx_0)]
block script.Counter._ready rel7 uses [ctx_0, self_1]
block script.Counter._ready halt8 uses [ctx_0] facts [isRun(ctx_0)]
block script.Counter._ready go9 uses [ctx_0, self_1]
block script.Counter._ready chk10 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Counter._ready go11 uses [ctx_0, self_1, t_6]
block script.Counter._ready chk12 uses [ctx_0, self_1, t_6] facts [isRun(ctx_0)]
block script.Counter._ready failed13 uses [t_6]
block script.Counter._ready rel14 uses [z_20]
block script.Counter._ready go15 uses [ctx_0, self_1, z_3]
block script.Counter._ready chk16 uses [ctx_0, self_1, z_3] facts [isRun(ctx_0)]
block script.Counter.extends._ready ok1 uses [ctx_0, self_1]
block script.Counter.extends._ready bad3 uses [ctx_0, self_1]
block script.Counter.extends._ready ok5 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]

script.Counter.var.count(Ctx, script.Counter) -> (int) {
start0(ctx_0: Ctx, self_1: script.Counter):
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

script.Counter.class.attach(Ctx, script.Counter) -> () {
start0(ctx_0: Ctx, self_1: script.Counter):
    ok_12: bool = check depthOk(@rt.depth())
    case ok_12 {
        false() -> bad6()
        true() -> ok8()
    }
ok1(z_3: int):
    ok_7: bool = check @rt.binding_live.script.Counter(self_1)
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
    old_4: Empty+int = swap member.script.Counter.count(self_1, Full(z_3))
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
    call script.Counter.var.count(ctx_0, self_1) @count#init_0 {
        ok(y_2) -> ok1(y_2)
        fault(y_8) -> fault5(y_8)
    }
}

script.Counter.step(Ctx, script.Counter, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.Counter, n_0_2: int):
    jump head_2(0, 0)
out1(r_15: int):
    ok_42: bool = check @rt.binding_live.script.Counter(self_1)
    case ok_42 {
        false() -> bad26()
        true() -> ok28()
    }
head_2(i_1_3: int, acc_1_4: int):
    t_5: bool = pure ltInt(i_1_3, n_0_2)
    case t_5 {
        false() -> false4()
        true() -> true5()
    }
out3(r_14: int):
    jump out1(r_14)
false4():
    jump out3(acc_1_4)
true5():
    t_7: int = pure modInt(i_1_3, 3)
    t_8: bool = pure eqInt(t_7, 0)
    case t_8 {
        false() -> false9()
        true() -> true10()
    }
out6(r_12: int):
    t_13: int = pure addInt(i_1_3, 1)
    jump head_2(t_13, r_12)
next_7(acc_2_6: int):
    jump out6(acc_2_6)
out8():
    jump out8()
false9():
    t_9: int = pure subInt(acc_1_4, 1)
    jump next_7(t_9)
true10():
    t_10: int = pure divInt(i_1_3, 2)
    t_11: int = pure addInt(acc_1_4, t_10)
    jump next_7(t_11)
got11(z_17: int):
    t_18: int = pure addInt(z_17, r_15)
    ok_36: bool = check @rt.binding_live.script.Counter(self_1)
    case ok_36 {
        false() -> bad21()
        true() -> ok23()
    }
got12(z_21: int):
    case ctx_0 {
        sync(i_26) -> go14()
        run(t_27) -> chk15(t_27)
    }
halt13(z_22: Reason):
    end stop(z_22)
go14():
    end ok(z_21)
chk15(z_23: &Task):
    plan_24: Empty+Reason = load rt.task_plan(z_23)
    case plan_24 {
        Empty() -> go14()
        Full(r_25) -> halt13(r_25)
    }
bad16():
    ask rt.fail.SlotEmpty(step#func_35) @step#func_35 {
        failed(y_28) -> failed17(y_28)
    }
failed17(z_29: Fault):
    end fault(z_29)
bad18():
    ask rt.fail.BindingTerminated(step#func_35) @step#func_35 {
        failed(y_31) -> failed19(y_31)
    }
failed19(z_32: Fault):
    end fault(z_32)
ok20():
    t_20: Empty+int = load member.script.Counter.count(self_1)
    case t_20 {
        Empty() -> bad16()
        Full(o_30) -> got12(o_30)
    }
bad21():
    ask rt.fail.BindingTerminated(step#func_31) @step#func_31 {
        failed(y_34) -> failed22(y_34)
    }
failed22(z_35: Fault):
    end fault(z_35)
ok23():
    old_19: Empty+int = swap member.script.Counter.count(self_1, Full(t_18))
    ok_33: bool = check @rt.binding_live.script.Counter(self_1)
    case ok_33 {
        false() -> bad18()
        true() -> ok20()
    }
bad24():
    ask rt.fail.SlotEmpty(step#func_32) @step#func_32 {
        failed(y_37) -> failed25(y_37)
    }
failed25(z_38: Fault):
    end fault(z_38)
bad26():
    ask rt.fail.BindingTerminated(step#func_32) @step#func_32 {
        failed(y_40) -> failed27(y_40)
    }
failed27(z_41: Fault):
    end fault(z_41)
ok28():
    t_16: Empty+int = load member.script.Counter.count(self_1)
    case t_16 {
        Empty() -> bad24()
        Full(o_39) -> got11(o_39)
    }
}

script.Counter.tick(Ctx, script.Counter) -> () {
start0(ctx_0: Ctx, self_1: script.Counter):
    t_2: Node = pure view(self_1)
    ok_76: bool = check @rt.object_alive(t_2)
    case ok_76 {
        false() -> bad44()
        true() -> ok46()
    }
ok1(z_4: SceneTree):
    case ctx_0 {
        sync(i_70) -> go41()
        run(t_71) -> chk42(t_71)
    }
halt2(z_5: Reason):
    end stop(z_5)
waiting3(z_8: Ticket[()]):
    case ctx_0 {
        sync(i_60) -> go35()
        run(t_61) -> chk36(t_61)
    }
halt4(z_9: Reason):
    end stop(z_9) hand(t_6)
woke5(z_10: ()):
    case ctx_0 {
        sync(i_44) -> go27()
        run(t_45) -> chk28(t_45)
    }
halt6(z_11: Reason):
    end stop(z_11) hand(t_6)
rel7():
    t_12: Empty+bool = load rt.binding_live.script.Counter(self_1)
    case t_12 {
        Empty() -> bad22()
        Full(o_33) -> got9(o_33)
    }
out8(r_34: int):
    case ctx_0 {
        sync(i_39) -> go25()
        run(t_40) -> chk26(t_40)
    }
got9(z_13: bool):
    case z_13 {
        false() -> false10()
        true() -> true12()
    }
false10():
    ask rt.fail.BindingTerminated(tick#func_10) @tick#func_10 {
        failed(y_14) -> failed11(y_14)
    }
failed11(z_15: Fault):
    end fault(z_15)
true12():
    ok_30: bool = check depthOk(@rt.depth())
    case ok_30 {
        false() -> bad19()
        true() -> ok21()
    }
ok13(z_17: int):
    case ctx_0 {
        sync(i_22) -> go15()
        run(t_23) -> chk16(t_23)
    }
halt14(z_18: Reason):
    end stop(z_18)
go15():
    jump out8(z_17)
chk16(z_19: &Task):
    plan_20: Empty+Reason = load rt.task_plan(z_19)
    case plan_20 {
        Empty() -> go15()
        Full(r_21) -> halt14(r_21)
    }
fault17(z_25: Fault):
    end fault(z_25)
stop18(z_27: Reason):
    end stop(z_27)
bad19():
    ask rt.fail.CallDepth(tick#func_10) @tick#func_10 {
        failed(y_28) -> failed20(y_28)
    }
failed20(z_29: Fault):
    end fault(z_29)
ok21():
    call script.Counter.step(ctx_0, self_1, 10) @tick#func_10 {
        ok(y_16) -> ok13(y_16)
        fault(y_24) -> fault17(y_24)
        stop(y_26) -> stop18(y_26)
    }
bad22():
    ask rt.fail.BindingTerminated(tick#func_10) @tick#func_10 {
        failed(y_31) -> failed23(y_31)
    }
failed23(z_32: Fault):
    end fault(z_32)
halt24(z_35: Reason):
    end stop(z_35)
go25():
    end ok()
chk26(z_36: &Task):
    plan_37: Empty+Reason = load rt.task_plan(z_36)
    case plan_37 {
        Empty() -> go25()
        Full(r_38) -> halt24(r_38)
    }
go27():
    ask value.drop[Object](t_6) @ℓ {
        done() -> rel7()
    }
chk28(z_41: &Task):
    plan_42: Empty+Reason = load rt.task_plan(z_41)
    case plan_42 {
        Empty() -> go27()
        Full(r_43) -> halt6(r_43)
    }
stopped29(z_46: Reason):
    end stop(z_46) hand(t_6)
deep30():
    ask rt.fail.CallDepth(tick#func_2) @tick#func_2 {
        failed(y_47) -> failed31(y_47)
    }
failed31(z_48: Fault):
    end fault(z_48) hand(t_6)
halt32(z_51: Reason):
    end stop(z_51) hand(t_6)
go33():
    park z_8 {
        resume(v_49) -> woke5(v_49),
        stop(why_50) -> stopped29(why_50),
        deep -> deep30()
    }
chk34(z_52: &Task):
    plan_53: Empty+Reason = load rt.task_plan(z_52)
    case plan_53 {
        Empty() -> go33()
        Full(r_54) -> halt32(r_54)
    }
go35():
    case ctx_0 {
        sync(i_55) -> go33()
        run(t_56) -> chk34(t_56)
    }
chk36(z_57: &Task):
    plan_58: Empty+Reason = load rt.task_plan(z_57)
    case plan_58 {
        Empty() -> go35()
        Full(r_59) -> halt4(r_59)
    }
failed37(z_63: Fault):
    end fault(z_63) hand(t_6)
bad38():
    ask rt.fail.SignalSourceGone(tick#func_3) @tick#func_3 {
        failed(y_64) -> failed39(y_64)
    }
failed39(z_65: Fault):
    end fault(z_65) hand(t_6)
ok40():
    ask task.wait_signal.SceneTree.process_frame(t_6) @tick#func_3 {
        waiting(y_7) -> waiting3(y_7)
        failed(y_62) -> failed37(y_62)
    }
go41():
    t_6: Object = pure view(z_4)
    ok_66: bool = check @rt.object_alive(t_6)
    case ok_66 {
        false() -> bad38()
        true() -> ok40()
    }
chk42(z_67: &Task):
    plan_68: Empty+Reason = load rt.task_plan(z_67)
    case plan_68 {
        Empty() -> go41()
        Full(r_69) -> halt2(r_69)
    }
null43(z_73: Fault):
    end fault(z_73)
bad44():
    ask rt.fail.ObjectFreed(tick#func_5) @tick#func_5 {
        failed(y_74) -> failed45(y_74)
    }
failed45(z_75: Fault):
    end fault(z_75)
ok46():
    ask engine.call.Node.get_tree(t_2) @tick#func_5 {
        ok(y_3) -> ok1(y_3)
        null(y_72) -> null43(y_72)
    }
}

script.Counter._ready(Ctx, script.Counter) -> () {
start0(ctx_0: Ctx, self_1: script.Counter):
    ask task.start.script.Counter.tick(ctx_0, self_1) @_ready#func_4 {
        started(y_2) -> started1(y_2)
        failed(y_26) -> failed17(y_26)
    }
started1(z_3: Task[()]):
    case ctx_0 {
        sync(i_24) -> go15()
        run(t_25) -> chk16(t_25)
    }
halt2(z_4: Reason):
    o_5: Task = pure view(z_3)
    ask task.release(o_5) @ℓ {
        done() -> rel3()
    }
rel3():
    end stop(z_4)
done4():
    case ctx_0 {
        sync(i_17) -> go11()
        run(t_18) -> chk12(t_18)
    }
halt5(z_7: Reason):
    ask task.release(t_6) @ℓ {
        done() -> rel6()
    }
rel6():
    end stop(z_7)
rel7():
    case ctx_0 {
        sync(i_12) -> go9()
        run(t_13) -> chk10(t_13)
    }
halt8(z_8: Reason):
    end stop(z_8)
go9():
    end ok()
chk10(z_9: &Task):
    plan_10: Empty+Reason = load rt.task_plan(z_9)
    case plan_10 {
        Empty() -> go9()
        Full(r_11) -> halt8(r_11)
    }
go11():
    ask task.release(t_6) @ℓ {
        done() -> rel7()
    }
chk12(z_14: &Task):
    plan_15: Empty+Reason = load rt.task_plan(z_14)
    case plan_15 {
        Empty() -> go11()
        Full(r_16) -> halt5(r_16)
    }
failed13(z_20: Fault):
    ask task.release(t_6) @ℓ {
        done() -> rel14()
    }
rel14():
    end fault(z_20)
go15():
    t_6: Task = pure view(z_3)
    ask task.detach(t_6, self_1) @_ready#func_6 {
        done() -> done4()
        failed(y_19) -> failed13(y_19)
    }
chk16(z_21: &Task):
    plan_22: Empty+Reason = load rt.task_plan(z_21)
    case plan_22 {
        Empty() -> go15()
        Full(r_23) -> halt2(r_23)
    }
failed17(z_27: Fault):
    end fault(z_27)
}

script.Counter.extends._ready(Ctx, script.Counter) -> () {
start0(ctx_0: Ctx, self_1: script.Counter):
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
    call script.Counter._ready(ctx_0, self_1) @ℓ {
        ok() -> ok1()
        fault(y_2) -> fault2(y_2)
    }
}
