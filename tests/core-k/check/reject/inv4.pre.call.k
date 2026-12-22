type Object = class
type Node = class extends Object
type SceneTree = class extends Object
type script.Counter = class extends Node
type Task[R] = class
storage member.script.Counter.count(script.Counter): int shared pre @rt.binding_live(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live(script.Counter): bool ro shared
storage rt.object_alive(Object): bool ro shared
storage rt.depth(): int ro
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request rt.fail.SignalSourceGone(Site) fails SignalSourceGone { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request task.release(Task) take [0] yields releases { done() }
request engine.call.Node.get_tree(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(SceneTree) null(Fault) fault }
request task.wait_signal.SceneTree.process_frame(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request task.start.script.Counter.tick(Ctx, script.Counter) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.detach(Task, script.Counter) borrow [0, 1] { done() failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Counter.init.count(Ctx, script.Counter) -> (int) delta 1 { ok fault stop }
contract script.Counter.create(Ctx, script.Counter) -> () ctx sync final { ok fault }
contract script.Counter.step(Ctx, script.Counter, int) -> (int) delta 1 { ok fault stop }
contract script.Counter.tick(Ctx, script.Counter) -> () ctx run final { ok fault stop }
contract script.Counter._ready(Ctx, script.Counter) -> () delta 1 { ok fault stop }
contract script.Counter.host._ready(Ctx, script.Counter) -> () ctx sync final { ok fault }
block script.Counter.create ok1 uses [ctx_0, self_1]
block script.Counter.create bad2 uses [ctx_0, self_1, z_3]
block script.Counter.create ok4 uses [ctx_0, self_1, z_3] facts [@rt.binding_live(self_1)]
block script.Counter.create bad6 uses [ctx_0, self_1]
block script.Counter.create ok8 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Counter.step out1 uses [ctx_0, self_1, n_2]
block script.Counter.step head_2 uses [ctx_0, self_1, n_2]
block script.Counter.step out3 uses [ctx_0, self_1, n_2, i_1_3, acc_1_4]
block script.Counter.step false4 uses [ctx_0, self_1, n_2, i_1_3, acc_1_4]
block script.Counter.step true5 uses [ctx_0, self_1, n_2, i_1_3, acc_1_4]
block script.Counter.step out6 uses [ctx_0, self_1, n_2, i_1_3, acc_1_4]
block script.Counter.step next_7 uses [ctx_0, self_1, n_2, i_1_3, acc_1_4]
block script.Counter.step false9 uses [ctx_0, self_1, n_2, i_1_3, acc_1_4]
block script.Counter.step true10 uses [ctx_0, self_1, n_2, i_1_3, acc_1_4]
block script.Counter.step got11 uses [ctx_0, self_1, n_2, r_15]
block script.Counter.step got12 uses [ctx_0, self_1, n_2, r_15, z_17]
block script.Counter.step bad13 uses [ctx_0, self_1, n_2, r_15, z_17]
block script.Counter.step bad15 uses [ctx_0, self_1, n_2, r_15, z_17]
block script.Counter.step ok17 uses [ctx_0, self_1, n_2, r_15, z_17] facts [@rt.binding_live(self_1)]
block script.Counter.step bad18 uses [ctx_0, self_1, n_2, r_15, z_17, t_18]
block script.Counter.step ok20 uses [ctx_0, self_1, n_2, r_15, z_17, t_18] facts [@rt.binding_live(self_1)]
block script.Counter.step bad21 uses [ctx_0, self_1, n_2, r_15]
block script.Counter.step bad23 uses [ctx_0, self_1, n_2, r_15]
block script.Counter.step ok25 uses [ctx_0, self_1, n_2, r_15] facts [@rt.binding_live(self_1)]
block script.Counter.tick ok1 uses [ctx_0, self_1]
block script.Counter.tick waiting2 uses [ctx_0, self_1]
block script.Counter.tick woke3 uses [ctx_0, self_1]
block script.Counter.tick ok4 uses [ctx_0, self_1]
block script.Counter.tick bad6 uses [ctx_0, self_1]
block script.Counter.tick ok8 uses [ctx_0, self_1]
block script.Counter.tick bad11 uses [ctx_0, self_1, t_5]
block script.Counter.tick ok13 uses [ctx_0, self_1, t_5] facts [@rt.object_alive(t_5)]
block script.Counter.tick bad15 uses [ctx_0, self_1, t_2]
block script.Counter.tick ok17 uses [ctx_0, self_1, t_2] facts [@rt.object_alive(t_2)]
block script.Counter._ready started1 uses [ctx_0, self_1]
block script.Counter._ready done2 uses [ctx_0, self_1, t_4]
block script.Counter._ready rel3 uses [ctx_0, self_1]
block script.Counter._ready failed4 uses [t_4]
block script.Counter._ready rel5 uses [z_6]
block script.Counter.host._ready ok1 uses [ctx_0, self_1]
block script.Counter.host._ready bad3 uses [ctx_0, self_1]
block script.Counter.host._ready ok5 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]

script.Counter.init.count(Ctx, script.Counter) -> (int) {
start0(ctx_0: Ctx, self_1: script.Counter):
    end ok(0)
}

script.Counter.create(Ctx, script.Counter) -> () {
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
    ask rt.fail.BindingTerminated(create#func_1) @create#func_1 {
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
    ask rt.fail.CallDepth(create#func_2) @create#func_2 {
        failed(y_10) -> failed7(y_10)
    }
failed7(z_11: Fault):
    end fault(z_11)
ok8():
    call script.Counter.init.count(ctx_0, self_1) @create#func_2 {
        ok(y_2) -> ok1(y_2)
        fault(y_8) -> fault5(y_8)
    }
}

script.Counter.step(Ctx, script.Counter, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.Counter, n_2: int):
    jump head_2(0, 0)
out1(r_15: int):
    ok_36: bool = check @rt.binding_live(self_1)
    case ok_36 {
        false() -> bad23()
        true() -> ok25()
    }
head_2(i_1_3: int, acc_1_4: int):
    t_5: bool = pure ltInt(i_1_3, n_2)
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
    ok_30: bool = check @rt.binding_live(self_1)
    case ok_30 {
        false() -> bad18()
        true() -> ok20()
    }
got12(z_21: int):
    end ok(z_21)
bad13():
    ask rt.fail.SlotEmpty(step#func_1) @step#func_1 {
        failed(y_22) -> failed14(y_22)
    }
failed14(z_23: Fault):
    end fault(z_23)
bad15():
    ask rt.fail.BindingTerminated(step#func_1) @step#func_1 {
        failed(y_25) -> failed16(y_25)
    }
failed16(z_26: Fault):
    end fault(z_26)
ok17():
    t_20: Empty+int = load member.script.Counter.count(self_1)
    case t_20 {
        Empty() -> bad13()
        Full(o_24) -> got12(o_24)
    }
bad18():
    ask rt.fail.BindingTerminated(step#func_2) @step#func_2 {
        failed(y_28) -> failed19(y_28)
    }
failed19(z_29: Fault):
    end fault(z_29)
ok20():
    old_19: Empty+int = swap member.script.Counter.count(self_1, Full(t_18))
    ok_27: bool = check @rt.binding_live(self_1)
    case ok_27 {
        false() -> bad15()
        true() -> ok17()
    }
bad21():
    ask rt.fail.SlotEmpty(step#func_3) @step#func_3 {
        failed(y_31) -> failed22(y_31)
    }
failed22(z_32: Fault):
    end fault(z_32)
bad23():
    ask rt.fail.BindingTerminated(step#func_3) @step#func_3 {
        failed(y_34) -> failed24(y_34)
    }
failed24(z_35: Fault):
    end fault(z_35)
ok25():
    t_16: Empty+int = load member.script.Counter.count(self_1)
    case t_16 {
        Empty() -> bad21()
        Full(o_33) -> got11(o_33)
    }
}

script.Counter.tick(Ctx, script.Counter) -> () {
start0(ctx_0: Ctx, self_1: script.Counter):
    t_2: Node = pure view(self_1)
    ok_28: bool = check @rt.object_alive(t_2)
    case ok_28 {
        false() -> bad15()
        true() -> ok17()
    }
ok1(z_4: SceneTree):
    t_5: Object = pure view(z_4)
    ok_23: bool = check @rt.object_alive(t_5)
    case ok_23 {
        false() -> bad11()
        true() -> ok13()
    }
waiting2(z_7: Ticket[()]):
    park z_7 {
        resume(v_17) -> woke3(v_17),
        stop(why_18) -> stopped9(why_18),
        deep -> bad6()
    }
woke3(z_8: ()):
    ok_15: bool = check depthOk(@rt.depth())
    case ok_15 {
        false() -> bad6()
        true() -> ok8()
    }
ok4(z_10: int):
    end ok()
fault5(z_12: Fault):
    end fault(z_12)
bad6():
    ask rt.fail.CallDepth(tick#func_1) @tick#func_1 {
        failed(y_13) -> failed7(y_13)
    }
failed7(z_14: Fault):
    end fault(z_14)
ok8():
    call script.Counter.step(ctx_0, self_1, 10) @tick#func_1 {
        ok(y_9) -> ok4(y_9)
        fault(y_11) -> fault5(y_11)
    }
stopped9(z_16: Reason):
    end stop(z_16)
failed10(z_20: Fault):
    end fault(z_20)
bad11():
    ask rt.fail.SignalSourceGone(tick#func_2) @tick#func_2 {
        failed(y_21) -> failed12(y_21)
    }
failed12(z_22: Fault):
    end fault(z_22)
ok13():
    ask task.wait_signal.SceneTree.process_frame(t_5) @tick#func_2 {
        waiting(y_6) -> waiting2(y_6)
        failed(y_19) -> failed10(y_19)
    }
null14(z_25: Fault):
    end fault(z_25)
bad15():
    ask rt.fail.ObjectFreed(tick#func_3) @tick#func_3 {
        failed(y_26) -> failed16(y_26)
    }
failed16(z_27: Fault):
    end fault(z_27)
ok17():
    ask engine.call.Node.get_tree(t_2) @tick#func_3 {
        ok(y_3) -> ok1(y_3)
        null(y_24) -> null14(y_24)
    }
}

script.Counter._ready(Ctx, script.Counter) -> () {
start0(ctx_0: Ctx, self_1: script.Counter):
    ask task.start.script.Counter.tick(ctx_0, self_1) @_ready#func_1 {
        started(y_2) -> started1(y_2)
        failed(y_7) -> failed6(y_7)
    }
started1(z_3: Task[()]):
    t_4: Task = pure view(z_3)
    ask task.detach(t_4, self_1) @_ready#func_2 {
        done() -> done2()
        failed(y_5) -> failed4(y_5)
    }
done2():
    ask task.release(t_4) @ℓ {
        done() -> rel3()
    }
rel3():
    end ok()
failed4(z_6: Fault):
    ask task.release(t_4) @ℓ {
        done() -> rel5()
    }
rel5():
    end fault(z_6)
failed6(z_8: Fault):
    end fault(z_8)
}

script.Counter.host._ready(Ctx, script.Counter) -> () {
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
    ask rt.fail.CallDepth(host._ready#func_1) @host._ready#func_1 {
        failed(y_4) -> failed4(y_4)
    }
failed4(z_5: Fault):
    end fault(z_5)
ok5():
    call script.Counter._ready(ctx_0, self_1) @host._ready#func_1 {
        ok() -> ok1()
        fault(y_2) -> fault2(y_2)
    }
}
