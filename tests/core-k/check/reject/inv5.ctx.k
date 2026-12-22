type Node = class
type SceneTree = class
type script.Counter = class extends Node
type Task = class
storage member.script.Counter.count(script.Counter): int empty SlotEmpty
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request task.release(Task) take [0] releases { done() }
request engine.call.Node.get_tree(Node) borrow [0] yields { ok(SceneTree) null(Fault) fault }
request task.wait_signal.SceneTree.process_frame(SceneTree) borrow [0] yields { waiting(Ticket[()]) failed(Fault) fault }
request task.start.script.Counter.tick(Ctx, script.Counter) borrow [1] yields { started(Task) failed(Fault) fault }
request task.detach(Task, script.Counter) borrow [0, 1] { done() failed(Fault) fault }
contract script.Counter.init.count(Ctx, script.Counter) -> (int) ctx run delta 1 { ok fault stop }
contract script.Counter.create(Ctx, script.Counter) -> () ctx sync final { ok fault }
contract script.Counter.step(Ctx, script.Counter, int) -> (int) delta 1 { ok fault stop }
contract script.Counter.tick(Ctx, script.Counter) -> () ctx run final { ok fault stop }
contract script.Counter._ready(Ctx, script.Counter) -> () delta 1 { ok fault stop }
contract script.Counter.host._ready(Ctx, script.Counter) -> () ctx sync final { ok fault }
block script.Counter.create ok1 uses [ctx_0, self_1]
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
block script.Counter.step bad15 uses [ctx_0, self_1, n_2, r_15]
block script.Counter.tick ok1 uses [ctx_0, self_1]
block script.Counter.tick waiting2 uses [ctx_0, self_1]
block script.Counter.tick woke3 uses [ctx_0, self_1]
block script.Counter.tick ok4 uses [ctx_0, self_1]
block script.Counter._ready started1 uses [ctx_0, self_1]
block script.Counter._ready done2 uses [ctx_0, self_1, z_3]
block script.Counter._ready rel3 uses [ctx_0, self_1]
block script.Counter._ready failed4 uses [z_3]
block script.Counter._ready rel5 uses [z_5]
block script.Counter.host._ready ok1 uses [ctx_0, self_1]

script.Counter.init.count(Ctx, script.Counter) -> (int) {
start0(ctx_0: Ctx, self_1: script.Counter):
    end ok(0)
}

script.Counter.create(Ctx, script.Counter) -> () {
start0(ctx_0: Ctx, self_1: script.Counter):
    call script.Counter.init.count(ctx_0, self_1) @create#func_1 {
        ok(y_2) -> ok1(y_2)
        fault(y_5) -> fault2(y_5)
    }
ok1(z_3: int):
    old_4: Empty+int = swap member.script.Counter.count(self_1, Full(z_3))
    end ok()
fault2(z_6: Fault):
    end fault(z_6)
}

script.Counter.step(Ctx, script.Counter, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.Counter, n_2: int):
    jump head_2(0, 0)
out1(r_15: int):
    t_16: Empty+int = load member.script.Counter.count(self_1)
    case t_16 {
        Empty() -> bad15()
        Full(o_27) -> got11(o_27)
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
    old_19: Empty+int = swap member.script.Counter.count(self_1, Full(t_18))
    t_20: Empty+int = load member.script.Counter.count(self_1)
    case t_20 {
        Empty() -> bad13()
        Full(o_24) -> got12(o_24)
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
    ask rt.fail.SlotEmpty(step#func_2) @step#func_2 {
        failed(y_25) -> failed16(y_25)
    }
failed16(z_26: Fault):
    end fault(z_26)
}

script.Counter.tick(Ctx, script.Counter) -> () {
start0(ctx_0: Ctx, self_1: script.Counter):
    t_2: Node = pure view(self_1)
    ask engine.call.Node.get_tree(t_2) @tick#func_1 {
        ok(y_3) -> ok1(y_3)
        null(y_17) -> null8(y_17)
    }
ok1(z_4: SceneTree):
    ask task.wait_signal.SceneTree.process_frame(z_4) @tick#func_2 {
        waiting(y_5) -> waiting2(y_5)
        failed(y_15) -> failed7(y_15)
    }
waiting2(z_6: Ticket[()]):
    park z_6 {
        resume(v_13) -> woke3(v_13),
        stop(why_14) -> stopped6(why_14)
    }
woke3(z_7: ()):
    call script.Counter.step(ctx_0, self_1, 10) @tick#func_3 {
        ok(y_8) -> ok4(y_8)
        fault(y_10) -> fault5(y_10)
    }
ok4(z_9: int):
    end ok()
fault5(z_11: Fault):
    end fault(z_11)
stopped6(z_12: Reason):
    end stop(z_12)
failed7(z_16: Fault):
    end fault(z_16)
null8(z_18: Fault):
    end fault(z_18)
}

script.Counter._ready(Ctx, script.Counter) -> () {
start0(ctx_0: Ctx, self_1: script.Counter):
    ask task.start.script.Counter.tick(ctx_0, self_1) @_ready#func_1 {
        started(y_2) -> started1(y_2)
        failed(y_6) -> failed6(y_6)
    }
started1(z_3: Task):
    ask task.detach(z_3, self_1) @_ready#func_2 {
        done() -> done2()
        failed(y_4) -> failed4(y_4)
    }
done2():
    ask task.release(z_3) @ℓ {
        done() -> rel3()
    }
rel3():
    end ok()
failed4(z_5: Fault):
    ask task.release(z_3) @ℓ {
        done() -> rel5()
    }
rel5():
    end fault(z_5)
failed6(z_7: Fault):
    end fault(z_7)
}

script.Counter.host._ready(Ctx, script.Counter) -> () {
start0(ctx_0: Ctx, self_1: script.Counter):
    call script.Counter._ready(ctx_0, self_1) @host._ready#func_1 {
        ok() -> ok1()
        fault(y_2) -> fault2(y_2)
    }
ok1():
    end ok()
fault2(z_3: Fault):
    end fault(z_3)
}
