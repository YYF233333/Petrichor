type Object = class
type MainLoop = class extends Object
type Node = class extends Object
type SceneTree = class extends MainLoop
type script.Counter = class extends Node
type Task[R] = class
storage member.script.Counter.count(script.Counter): int shared pre @rt.binding_live(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live(Object): bool ro shared empty BindingTerminated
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
request task.wait_signal.SceneTree.process_frame(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request engine.call.Node.get_tree(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(SceneTree) null(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Counter.var.count(Ctx, script.Counter) -> (int) delta 1 { ok fault stop }
contract script.Counter.class.new(Ctx, script.Counter) -> () ctx sync final { ok fault }
contract script.Counter.step(Ctx, script.Counter, int) -> (int) delta 1 { ok fault stop }
contract script.Counter.tick(Ctx, script.Counter) -> () ctx run final { ok fault stop }
contract script.Counter._ready(Ctx, script.Counter) -> () delta 1 { ok fault stop }
contract script.Counter.extends._ready(Ctx, script.Counter) -> () ctx sync final { ok fault }
block script.Counter.var.count halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Counter.var.count go2 uses [ctx_0, self_1]
block script.Counter.var.count chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Counter.class.new ok1 uses [ctx_0, self_1]
block script.Counter.class.new bad2 uses [ctx_0, self_1, z_3]
block script.Counter.class.new ok4 uses [ctx_0, self_1, z_3] facts [@rt.binding_live(self_1)]
block script.Counter.class.new bad6 uses [ctx_0, self_1]
block script.Counter.class.new ok8 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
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
block script.Counter.step ok20 uses [ctx_0, self_1, n_0_2, r_15] facts [@rt.binding_live(self_1)]
block script.Counter.step bad21 uses [ctx_0, self_1, n_0_2, r_15, t_18]
block script.Counter.step ok23 uses [ctx_0, self_1, n_0_2, r_15, t_18] facts [@rt.binding_live(self_1)]
block script.Counter.step bad24 uses [ctx_0, self_1, n_0_2, r_15]
block script.Counter.step bad26 uses [ctx_0, self_1, n_0_2, r_15]
block script.Counter.step ok28 uses [ctx_0, self_1, n_0_2, r_15] facts [@rt.binding_live(self_1)]
block script.Counter.tick ok1 uses [ctx_0, self_1]
block script.Counter.tick halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Counter.tick waiting3 uses [ctx_0, self_1]
block script.Counter.tick halt4 uses [ctx_0] facts [isRun(ctx_0)]
block script.Counter.tick woke5 uses [ctx_0, self_1]
block script.Counter.tick halt6 uses [ctx_0] facts [isRun(ctx_0)]
block script.Counter.tick out7 uses [ctx_0, self_1]
block script.Counter.tick got8 uses [ctx_0, self_1, t_12]
block script.Counter.tick false9 uses [ctx_0, self_1]
block script.Counter.tick true11 uses [ctx_0, self_1]
block script.Counter.tick ok12 uses [ctx_0, self_1]
block script.Counter.tick halt13 uses [ctx_0] facts [isRun(ctx_0)]
block script.Counter.tick go14 uses [ctx_0, self_1, z_18]
block script.Counter.tick chk15 uses [ctx_0, self_1, z_18] facts [isRun(ctx_0)]
block script.Counter.tick stop17 uses [ctx_0] facts [isRun(ctx_0)]
block script.Counter.tick bad18 uses [ctx_0, self_1]
block script.Counter.tick ok20 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Counter.tick bad21 uses [ctx_0, self_1, t_12]
block script.Counter.tick halt23 uses [ctx_0] facts [isRun(ctx_0)]
block script.Counter.tick go24 uses [ctx_0, self_1]
block script.Counter.tick chk25 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Counter.tick go26 uses [ctx_0, self_1, z_10]
block script.Counter.tick chk27 uses [ctx_0, self_1, z_10] facts [isRun(ctx_0)]
block script.Counter.tick deep29 uses [ctx_0, self_1, z_8]
block script.Counter.tick halt31 uses [ctx_0] facts [isRun(ctx_0)]
block script.Counter.tick go32 uses [ctx_0, self_1, z_8]
block script.Counter.tick chk33 uses [ctx_0, self_1, z_8] facts [isRun(ctx_0)]
block script.Counter.tick go34 uses [ctx_0, self_1, z_8]
block script.Counter.tick chk35 uses [ctx_0, self_1, z_8] facts [isRun(ctx_0)]
block script.Counter.tick bad37 uses [ctx_0, self_1, t_6]
block script.Counter.tick ok39 uses [ctx_0, self_1, t_6] facts [@rt.object_alive(t_6)]
block script.Counter.tick go40 uses [ctx_0, self_1, z_4]
block script.Counter.tick chk41 uses [ctx_0, self_1, z_4] facts [isRun(ctx_0)]
block script.Counter.tick bad43 uses [ctx_0, self_1, t_2]
block script.Counter.tick ok45 uses [ctx_0, self_1, t_2] facts [@rt.object_alive(t_2)]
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

script.Counter.class.new(Ctx, script.Counter) -> () {
start0(ctx_0: Ctx, self_1: script.Counter):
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
    old_4: Empty+int = swap member.script.Counter.count(self_1, Full(z_3))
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
    call script.Counter.var.count(ctx_0, self_1) @L0_0_1 {
        ok(y_2) -> ok1(y_2)
        fault(y_8) -> fault5(y_8)
    }
}

script.Counter.step(Ctx, script.Counter, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.Counter, n_0_2: int):
    jump head_2(0, 0)
out1(r_15: int):
    ok_42: bool = check @rt.binding_live(self_1)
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
    ok_36: bool = check @rt.binding_live(self_1)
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
    ask rt.fail.SlotEmpty(L0_56_57) @L0_56_57 {
        failed(y_28) -> failed17(y_28)
    }
failed17(z_29: Fault):
    end fault(z_29)
bad18():
    ask rt.fail.BindingTerminated(L0_56_57) @L0_56_57 {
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
    ask rt.fail.BindingTerminated(L0_51_54) @L0_51_54 {
        failed(y_34) -> failed22(y_34)
    }
failed22(z_35: Fault):
    end fault(z_35)
ok23():
    old_19: Empty+int = swap member.script.Counter.count(self_1, Full(t_18))
    ok_33: bool = check @rt.binding_live(self_1)
    case ok_33 {
        false() -> bad18()
        true() -> ok20()
    }
bad24():
    ask rt.fail.SlotEmpty(L0_51_52) @L0_51_52 {
        failed(y_37) -> failed25(y_37)
    }
failed25(z_38: Fault):
    end fault(z_38)
bad26():
    ask rt.fail.BindingTerminated(L0_51_52) @L0_51_52 {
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
    ok_77: bool = check @rt.object_alive(t_2)
    case ok_77 {
        false() -> bad43()
        true() -> ok45()
    }
ok1(z_4: SceneTree):
    case ctx_0 {
        sync(i_71) -> go40()
        run(t_72) -> chk41(t_72)
    }
halt2(z_5: Reason):
    end stop(z_5)
waiting3(z_8: Ticket[()]):
    case ctx_0 {
        sync(i_61) -> go34()
        run(t_62) -> chk35(t_62)
    }
halt4(z_9: Reason):
    end stop(z_9)
woke5(z_10: ()):
    case ctx_0 {
        sync(i_45) -> go26()
        run(t_46) -> chk27(t_46)
    }
halt6(z_11: Reason):
    end stop(z_11)
out7(r_35: int):
    case ctx_0 {
        sync(i_40) -> go24()
        run(t_41) -> chk25(t_41)
    }
got8(z_14: bool):
    case z_14 {
        false() -> false9()
        true() -> true11()
    }
false9():
    ask rt.fail.BindingTerminated(L0_9_13) @L0_9_13 {
        failed(y_15) -> failed10(y_15)
    }
failed10(z_16: Fault):
    end fault(z_16)
true11():
    ok_31: bool = check depthOk(@rt.depth())
    case ok_31 {
        false() -> bad18()
        true() -> ok20()
    }
ok12(z_18: int):
    case ctx_0 {
        sync(i_23) -> go14()
        run(t_24) -> chk15(t_24)
    }
halt13(z_19: Reason):
    end stop(z_19)
go14():
    jump out7(z_18)
chk15(z_20: &Task):
    plan_21: Empty+Reason = load rt.task_plan(z_20)
    case plan_21 {
        Empty() -> go14()
        Full(r_22) -> halt13(r_22)
    }
fault16(z_26: Fault):
    end fault(z_26)
stop17(z_28: Reason):
    end stop(z_28)
bad18():
    ask rt.fail.CallDepth(L0_9_13) @L0_9_13 {
        failed(y_29) -> failed19(y_29)
    }
failed19(z_30: Fault):
    end fault(z_30)
ok20():
    call script.Counter.step(ctx_0, self_1, 10) @L0_9_13 {
        ok(y_17) -> ok12(y_17)
        fault(y_25) -> fault16(y_25)
        stop(y_27) -> stop17(y_27)
    }
bad21():
    ask rt.fail.BindingTerminated(L0_9_13) @L0_9_13 {
        failed(y_32) -> failed22(y_32)
    }
failed22(z_33: Fault):
    end fault(z_33)
halt23(z_36: Reason):
    end stop(z_36)
go24():
    end ok()
chk25(z_37: &Task):
    plan_38: Empty+Reason = load rt.task_plan(z_37)
    case plan_38 {
        Empty() -> go24()
        Full(r_39) -> halt23(r_39)
    }
go26():
    t_12: Object = pure view(self_1)
    t_13: Empty+bool = load rt.binding_live(t_12)
    case t_13 {
        Empty() -> bad21()
        Full(o_34) -> got8(o_34)
    }
chk27(z_42: &Task):
    plan_43: Empty+Reason = load rt.task_plan(z_42)
    case plan_43 {
        Empty() -> go26()
        Full(r_44) -> halt6(r_44)
    }
stopped28(z_47: Reason):
    end stop(z_47)
deep29():
    ask rt.fail.CallDepth(L0_2_8) @L0_2_8 {
        failed(y_48) -> failed30(y_48)
    }
failed30(z_49: Fault):
    end fault(z_49)
halt31(z_52: Reason):
    end stop(z_52)
go32():
    park z_8 {
        resume(v_50) -> woke5(v_50),
        stop(why_51) -> stopped28(why_51),
        deep -> deep29()
    }
chk33(z_53: &Task):
    plan_54: Empty+Reason = load rt.task_plan(z_53)
    case plan_54 {
        Empty() -> go32()
        Full(r_55) -> halt31(r_55)
    }
go34():
    case ctx_0 {
        sync(i_56) -> go32()
        run(t_57) -> chk33(t_57)
    }
chk35(z_58: &Task):
    plan_59: Empty+Reason = load rt.task_plan(z_58)
    case plan_59 {
        Empty() -> go34()
        Full(r_60) -> halt4(r_60)
    }
failed36(z_64: Fault):
    end fault(z_64)
bad37():
    ask rt.fail.SignalSourceGone(L0_3_8) @L0_3_8 {
        failed(y_65) -> failed38(y_65)
    }
failed38(z_66: Fault):
    end fault(z_66)
ok39():
    ask task.wait_signal.SceneTree.process_frame(t_6) @L0_3_8 {
        waiting(y_7) -> waiting3(y_7)
        failed(y_63) -> failed36(y_63)
    }
go40():
    t_6: Object = pure view(z_4)
    ok_67: bool = check @rt.object_alive(t_6)
    case ok_67 {
        false() -> bad37()
        true() -> ok39()
    }
chk41(z_68: &Task):
    plan_69: Empty+Reason = load rt.task_plan(z_68)
    case plan_69 {
        Empty() -> go40()
        Full(r_70) -> halt2(r_70)
    }
null42(z_74: Fault):
    end fault(z_74)
bad43():
    ask rt.fail.ObjectFreed(L0_3_6) @L0_3_6 {
        failed(y_75) -> failed44(y_75)
    }
failed44(z_76: Fault):
    end fault(z_76)
ok45():
    ask engine.call.Node.get_tree(t_2) @L0_3_6 {
        ok(y_3) -> ok1(y_3)
        null(y_73) -> null42(y_73)
    }
}

script.Counter._ready(Ctx, script.Counter) -> () {
start0(ctx_0: Ctx, self_1: script.Counter):
    ask task.start.script.Counter.tick(ctx_0, self_1) @L0_2_5 {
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
    ask task.detach(t_6, self_1) @L0_2_9 {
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
