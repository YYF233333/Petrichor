type CanvasItem = class extends Node
type Control = class extends CanvasItem
type Node = class extends Object
type Object = class
type Range = class extends Control
type script.Maker = class extends Node bound
type Task[R] = class
storage member.script.Maker.n(script.Maker): int shared pre @rt.binding_live.script.Maker(#0) else BindingTerminated empty SlotEmpty
storage member.script.Maker.heard(script.Maker): float shared pre @rt.binding_live.script.Maker(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Maker(script.Maker): bool ro shared empty BindingTerminated
storage rt.object_alive(Object): bool ro shared
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
storage member.script.Maker.bar(script.Maker): Range shared pre @rt.binding_live.script.Maker(#0) else BindingTerminated empty SlotEmpty
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SignalSourceGone(Site) fails SignalSourceGone { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request object.new[script.Maker](Type[script.Maker]) yields { made(script.Maker) failed(Fault) fault }
request task.start.script.Maker.listen(Ctx, script.Maker) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.detach(Task, script.Maker) borrow [0, 1] { done() failed(Fault) fault }
request task.release(Task) take [0] yields releases { done() }
request task.wait_signal.Range.value_changed(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[float]) failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Maker.class.var(Ctx, script.Maker) -> () delta 0 { ok fault stop }
contract script.Maker.class.attach(Ctx, script.Maker) -> () ctx sync final { ok fault }
contract script.Maker.class.new(Ctx) -> (script.Maker) delta 0 { ok fault stop }
contract script.Maker.another(Ctx, script.Maker, int) -> (script.Maker) delta 1 { ok fault stop }
contract script.Maker.extends.another(Ctx, script.Maker, int) -> (script.Maker) ctx sync final { ok fault }
contract script.Maker.listen(Ctx, script.Maker) -> () ctx run final { ok fault stop }
contract script.Maker.start_listen(Ctx, script.Maker, Range) -> () delta 1 { ok fault stop }
contract script.Maker.extends.start_listen(Ctx, script.Maker, Range) -> () ctx sync final { ok fault }
block script.Maker.class.var halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Maker.class.var go2 uses [ctx_0, self_1]
block script.Maker.class.var chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Maker.class.var bad4 uses [ctx_0, self_1]
block script.Maker.class.var ok6 uses [ctx_0, self_1] facts [@rt.binding_live.script.Maker(self_1)]
block script.Maker.class.var bad7 uses [ctx_0, self_1]
block script.Maker.class.var ok9 uses [ctx_0, self_1] facts [@rt.binding_live.script.Maker(self_1)]
block script.Maker.class.attach ok1 uses [ctx_0, self_1]
block script.Maker.class.new made1 uses [ctx_0]
block script.Maker.class.new halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Maker.class.new ok3 uses [ctx_0, z_3]
block script.Maker.class.new halt4 uses [ctx_0] facts [isRun(ctx_0)]
block script.Maker.class.new halt5 uses [ctx_0] facts [isRun(ctx_0)]
block script.Maker.class.new go6 uses [ctx_0, z_3]
block script.Maker.class.new chk7 uses [ctx_0, z_3] facts [isRun(ctx_0)]
block script.Maker.class.new go8 uses [ctx_0, z_3]
block script.Maker.class.new chk9 uses [ctx_0, z_3] facts [isRun(ctx_0)]
block script.Maker.class.new stop11 uses [ctx_0] facts [isRun(ctx_0)]
block script.Maker.class.new go12 uses [ctx_0, z_3]
block script.Maker.class.new chk13 uses [ctx_0, z_3] facts [isRun(ctx_0)]
block script.Maker.another ok1 uses [ctx_0, self_1, n_2]
block script.Maker.another halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Maker.another halt3 uses [ctx_0] facts [isRun(ctx_0)]
block script.Maker.another go4 uses [ctx_0, self_1, n_2, z_4]
block script.Maker.another chk5 uses [ctx_0, self_1, n_2, z_4] facts [isRun(ctx_0)]
block script.Maker.another bad6 uses [ctx_0, self_1, n_2, z_4]
block script.Maker.another ok8 uses [ctx_0, self_1, n_2, z_4] facts [@rt.binding_live.script.Maker(z_4)]
block script.Maker.another go9 uses [ctx_0, self_1, n_2, z_4]
block script.Maker.another chk10 uses [ctx_0, self_1, n_2, z_4] facts [isRun(ctx_0)]
block script.Maker.another stop12 uses [ctx_0] facts [isRun(ctx_0)]
block script.Maker.extends.another ok1 uses [ctx_0, self_1, n_2]
block script.Maker.extends.another bad3 uses [ctx_0, self_1, n_2]
block script.Maker.extends.another ok5 uses [ctx_0, self_1, n_2] facts [depthOk(@rt.depth())]
block script.Maker.listen got1 uses [ctx_0, self_1]
block script.Maker.listen waiting2 uses [ctx_0, self_1, t_4]
block script.Maker.listen halt3 uses [t_4, ctx_0] facts [isRun(ctx_0)]
block script.Maker.listen woke4 uses [ctx_0, self_1, t_4]
block script.Maker.listen halt5 uses [t_4, ctx_0] facts [isRun(ctx_0)]
block script.Maker.listen halt6 uses [t_4, ctx_0] facts [isRun(ctx_0)]
block script.Maker.listen go7 uses [ctx_0, self_1, z_8, t_4]
block script.Maker.listen chk8 uses [ctx_0, self_1, z_8, t_4] facts [isRun(ctx_0)]
block script.Maker.listen bad9 uses [ctx_0, self_1, z_8, t_4]
block script.Maker.listen failed10 uses [t_4]
block script.Maker.listen ok11 uses [ctx_0, self_1, z_8, t_4] facts [@rt.binding_live.script.Maker(self_1)]
block script.Maker.listen go12 uses [ctx_0, self_1, t_4, z_8]
block script.Maker.listen chk13 uses [ctx_0, self_1, t_4, z_8] facts [isRun(ctx_0)]
block script.Maker.listen stopped14 uses [t_4]
block script.Maker.listen deep15 uses [ctx_0, self_1, t_4, z_6]
block script.Maker.listen failed16 uses [t_4]
block script.Maker.listen halt17 uses [t_4, ctx_0] facts [isRun(ctx_0)]
block script.Maker.listen go18 uses [ctx_0, self_1, t_4, z_6]
block script.Maker.listen chk19 uses [ctx_0, self_1, t_4, z_6] facts [isRun(ctx_0)]
block script.Maker.listen go20 uses [ctx_0, self_1, t_4, z_6]
block script.Maker.listen chk21 uses [ctx_0, self_1, t_4, z_6] facts [isRun(ctx_0)]
block script.Maker.listen failed22 uses [t_4]
block script.Maker.listen bad23 uses [ctx_0, self_1, t_4]
block script.Maker.listen failed24 uses [t_4]
block script.Maker.listen ok25 uses [ctx_0, self_1, t_4] facts [@rt.object_alive(t_4)]
block script.Maker.listen bad26 uses [ctx_0, self_1]
block script.Maker.listen bad28 uses [ctx_0, self_1]
block script.Maker.listen ok30 uses [ctx_0, self_1] facts [@rt.binding_live.script.Maker(self_1)]
block script.Maker.start_listen started1 uses [ctx_0, self_1, bar_2]
block script.Maker.start_listen halt2 uses [z_5, ctx_0] facts [isRun(ctx_0)]
block script.Maker.start_listen rel3 uses [z_6, ctx_0] facts [isRun(ctx_0)]
block script.Maker.start_listen done4 uses [ctx_0, self_1, bar_2, t_8]
block script.Maker.start_listen halt5 uses [t_8, ctx_0] facts [isRun(ctx_0)]
block script.Maker.start_listen rel6 uses [z_9, ctx_0] facts [isRun(ctx_0)]
block script.Maker.start_listen halt7 uses [t_8, ctx_0] facts [isRun(ctx_0)]
block script.Maker.start_listen rel8 uses [z_10, ctx_0] facts [isRun(ctx_0)]
block script.Maker.start_listen go10 uses [ctx_0, self_1, bar_2, t_8]
block script.Maker.start_listen chk11 uses [ctx_0, self_1, bar_2, t_8] facts [isRun(ctx_0)]
block script.Maker.start_listen go12 uses [ctx_0, self_1, bar_2, t_8]
block script.Maker.start_listen chk13 uses [ctx_0, self_1, bar_2, t_8] facts [isRun(ctx_0)]
block script.Maker.start_listen failed14 uses [t_8]
block script.Maker.start_listen rel15 uses [z_22]
block script.Maker.start_listen go16 uses [ctx_0, self_1, bar_2, z_5]
block script.Maker.start_listen chk17 uses [ctx_0, self_1, bar_2, z_5] facts [isRun(ctx_0)]
block script.Maker.start_listen bad19 uses [ctx_0, self_1, bar_2]
block script.Maker.start_listen ok21 uses [ctx_0, self_1, bar_2] facts [@rt.binding_live.script.Maker(self_1)]
block script.Maker.extends.start_listen ok1 uses [ctx_0, self_1, bar_2]
block script.Maker.extends.start_listen bad3 uses [ctx_0, self_1, bar_2]
block script.Maker.extends.start_listen ok5 uses [ctx_0, self_1, bar_2] facts [depthOk(@rt.depth())]

script.Maker.class.var(Ctx, script.Maker) -> () {
start0(ctx_0: Ctx, self_1: script.Maker):
    ok_15: bool = check @rt.binding_live.script.Maker(self_1)
    case ok_15 {
        false() -> bad7()
        true() -> ok9()
    }
halt1(z_4: Reason):
    end stop(z_4)
go2():
    end ok()
chk3(z_5: &Task):
    plan_6: Empty+Reason = load rt.task_plan(z_5)
    case plan_6 {
        Empty() -> go2()
        Full(r_7) -> halt1(r_7)
    }
bad4():
    ask rt.fail.BindingTerminated(class#decl_2) @class#decl_2 {
        failed(y_10) -> failed5(y_10)
    }
failed5(z_11: Fault):
    end fault(z_11)
ok6():
    old_3: Empty+float = swap member.script.Maker.heard(self_1, Full(0x0000000000000000))
    case ctx_0 {
        sync(i_8) -> go2()
        run(t_9) -> chk3(t_9)
    }
bad7():
    ask rt.fail.BindingTerminated(class#decl_1) @class#decl_1 {
        failed(y_13) -> failed8(y_13)
    }
failed8(z_14: Fault):
    end fault(z_14)
ok9():
    old_2: Empty+int = swap member.script.Maker.n(self_1, Full(5))
    ok_12: bool = check @rt.binding_live.script.Maker(self_1)
    case ok_12 {
        false() -> bad4()
        true() -> ok6()
    }
}

script.Maker.class.attach(Ctx, script.Maker) -> () {
start0(ctx_0: Ctx, self_1: script.Maker):
    call script.Maker.class.var(ctx_0, self_1) @ℓ {
        ok() -> ok1()
        fault(y_2) -> fault2(y_2)
    }
ok1():
    end ok()
fault2(z_3: Fault):
    end fault(z_3)
}

script.Maker.class.new(Ctx) -> (script.Maker) {
start0(ctx_0: Ctx):
    d_1: Type[script.Maker] = pure type()
    ask object.new[script.Maker](d_1) @ℓ {
        made(y_2) -> made1(y_2)
        failed(y_26) -> failed14(y_26)
    }
made1(z_3: script.Maker):
    case ctx_0 {
        sync(i_24) -> go12()
        run(t_25) -> chk13(t_25)
    }
halt2(z_4: Reason):
    end stop(z_4)
ok3():
    case ctx_0 {
        sync(i_15) -> go8()
        run(t_16) -> chk9(t_16)
    }
halt4(z_5: Reason):
    end stop(z_5)
halt5(z_6: Reason):
    end stop(z_6)
go6():
    end ok(z_3)
chk7(z_7: &Task):
    plan_8: Empty+Reason = load rt.task_plan(z_7)
    case plan_8 {
        Empty() -> go6()
        Full(r_9) -> halt5(r_9)
    }
go8():
    case ctx_0 {
        sync(i_10) -> go6()
        run(t_11) -> chk7(t_11)
    }
chk9(z_12: &Task):
    plan_13: Empty+Reason = load rt.task_plan(z_12)
    case plan_13 {
        Empty() -> go8()
        Full(r_14) -> halt4(r_14)
    }
fault10(z_18: Fault):
    end fault(z_18)
stop11(z_20: Reason):
    end stop(z_20)
go12():
    call script.Maker.class.var(ctx_0, z_3) @ℓ {
        ok() -> ok3()
        fault(y_17) -> fault10(y_17)
        stop(y_19) -> stop11(y_19)
    }
chk13(z_21: &Task):
    plan_22: Empty+Reason = load rt.task_plan(z_21)
    case plan_22 {
        Empty() -> go12()
        Full(r_23) -> halt2(r_23)
    }
failed14(z_27: Fault):
    end fault(z_27)
}

script.Maker.another(Ctx, script.Maker, int) -> (script.Maker) {
start0(ctx_0: Ctx, self_1: script.Maker, n_2: int):
    call script.Maker.class.new(ctx_0) @another#func_1 {
        ok(y_3) -> ok1(y_3)
        fault(y_21) -> fault11(y_21)
        stop(y_23) -> stop12(y_23)
    }
ok1(z_4: script.Maker):
    case ctx_0 {
        sync(i_19) -> go9()
        run(t_20) -> chk10(t_20)
    }
halt2(z_5: Reason):
    end stop(z_5)
halt3(z_7: Reason):
    end stop(z_7)
go4():
    end ok(z_4)
chk5(z_8: &Task):
    plan_9: Empty+Reason = load rt.task_plan(z_8)
    case plan_9 {
        Empty() -> go4()
        Full(r_10) -> halt3(r_10)
    }
bad6():
    ask rt.fail.BindingTerminated(another#func_2) @another#func_2 {
        failed(y_13) -> failed7(y_13)
    }
failed7(z_14: Fault):
    end fault(z_14)
ok8():
    old_6: Empty+int = swap member.script.Maker.n(z_4, Full(n_2))
    case ctx_0 {
        sync(i_11) -> go4()
        run(t_12) -> chk5(t_12)
    }
go9():
    ok_15: bool = check @rt.binding_live.script.Maker(z_4)
    case ok_15 {
        false() -> bad6()
        true() -> ok8()
    }
chk10(z_16: &Task):
    plan_17: Empty+Reason = load rt.task_plan(z_16)
    case plan_17 {
        Empty() -> go9()
        Full(r_18) -> halt2(r_18)
    }
fault11(z_22: Fault):
    end fault(z_22)
stop12(z_24: Reason):
    end stop(z_24)
}

script.Maker.extends.another(Ctx, script.Maker, int) -> (script.Maker) {
start0(ctx_0: Ctx, self_1: script.Maker, n_2: int):
    ok_9: bool = check depthOk(@rt.depth())
    case ok_9 {
        false() -> bad3()
        true() -> ok5()
    }
ok1(z_4: script.Maker):
    end ok(z_4)
fault2(z_6: Fault):
    end fault(z_6)
bad3():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_7) -> failed4(y_7)
    }
failed4(z_8: Fault):
    end fault(z_8)
ok5():
    call script.Maker.another(ctx_0, self_1, n_2) @ℓ {
        ok(y_3) -> ok1(y_3)
        fault(y_5) -> fault2(y_5)
    }
}

script.Maker.listen(Ctx, script.Maker) -> () {
start0(ctx_0: Ctx, self_1: script.Maker):
    ok_51: bool = check @rt.binding_live.script.Maker(self_1)
    case ok_51 {
        false() -> bad28()
        true() -> ok30()
    }
got1(z_3: Range):
    t_4: Object = pure view(z_3)
    ok_45: bool = check @rt.object_alive(t_4)
    case ok_45 {
        false() -> bad23()
        true() -> ok25()
    }
waiting2(z_6: Ticket[float]):
    case ctx_0 {
        sync(i_39) -> go20()
        run(t_40) -> chk21(t_40)
    }
halt3(z_7: Reason):
    end stop(z_7) hand(t_4)
woke4(z_8: float):
    case ctx_0 {
        sync(i_23) -> go12()
        run(t_24) -> chk13(t_24)
    }
halt5(z_9: Reason):
    end stop(z_9) hand(t_4)
halt6(z_11: Reason):
    end stop(z_11) hand(t_4)
go7():
    end ok() hand(t_4)
chk8(z_12: &Task):
    plan_13: Empty+Reason = load rt.task_plan(z_12)
    case plan_13 {
        Empty() -> go7()
        Full(r_14) -> halt6(r_14)
    }
bad9():
    ask rt.fail.BindingTerminated(listen#func_5) @listen#func_5 {
        failed(y_17) -> failed10(y_17)
    }
failed10(z_18: Fault):
    end fault(z_18) hand(t_4)
ok11():
    old_10: Empty+float = swap member.script.Maker.heard(self_1, Full(z_8))
    case ctx_0 {
        sync(i_15) -> go7()
        run(t_16) -> chk8(t_16)
    }
go12():
    ok_19: bool = check @rt.binding_live.script.Maker(self_1)
    case ok_19 {
        false() -> bad9()
        true() -> ok11()
    }
chk13(z_20: &Task):
    plan_21: Empty+Reason = load rt.task_plan(z_20)
    case plan_21 {
        Empty() -> go12()
        Full(r_22) -> halt5(r_22)
    }
stopped14(z_25: Reason):
    end stop(z_25) hand(t_4)
deep15():
    ask rt.fail.CallDepth(listen#func_4) @listen#func_4 {
        failed(y_26) -> failed16(y_26)
    }
failed16(z_27: Fault):
    end fault(z_27) hand(t_4)
halt17(z_30: Reason):
    end stop(z_30) hand(t_4)
go18():
    park z_6 {
        resume(v_28) -> woke4(v_28),
        stop(why_29) -> stopped14(why_29),
        deep -> deep15()
    }
chk19(z_31: &Task):
    plan_32: Empty+Reason = load rt.task_plan(z_31)
    case plan_32 {
        Empty() -> go18()
        Full(r_33) -> halt17(r_33)
    }
go20():
    case ctx_0 {
        sync(i_34) -> go18()
        run(t_35) -> chk19(t_35)
    }
chk21(z_36: &Task):
    plan_37: Empty+Reason = load rt.task_plan(z_36)
    case plan_37 {
        Empty() -> go20()
        Full(r_38) -> halt3(r_38)
    }
failed22(z_42: Fault):
    end fault(z_42) hand(t_4)
bad23():
    ask rt.fail.SignalSourceGone(listen#func_3) @listen#func_3 {
        failed(y_43) -> failed24(y_43)
    }
failed24(z_44: Fault):
    end fault(z_44) hand(t_4)
ok25():
    ask task.wait_signal.Range.value_changed(t_4) @listen#func_3 {
        waiting(y_5) -> waiting2(y_5)
        failed(y_41) -> failed22(y_41)
    }
bad26():
    ask rt.fail.SlotEmpty(listen#func_1) @listen#func_1 {
        failed(y_46) -> failed27(y_46)
    }
failed27(z_47: Fault):
    end fault(z_47)
bad28():
    ask rt.fail.BindingTerminated(listen#func_1) @listen#func_1 {
        failed(y_49) -> failed29(y_49)
    }
failed29(z_50: Fault):
    end fault(z_50)
ok30():
    t_2: Empty+Range = load member.script.Maker.bar(self_1)
    case t_2 {
        Empty() -> bad26()
        Full(o_48) -> got1(o_48)
    }
}

script.Maker.start_listen(Ctx, script.Maker, Range) -> () {
start0(ctx_0: Ctx, self_1: script.Maker, bar_2: Range):
    ok_32: bool = check @rt.binding_live.script.Maker(self_1)
    case ok_32 {
        false() -> bad19()
        true() -> ok21()
    }
started1(z_5: Task[()]):
    case ctx_0 {
        sync(i_26) -> go16()
        run(t_27) -> chk17(t_27)
    }
halt2(z_6: Reason):
    o_7: Task = pure view(z_5)
    ask task.release(o_7) @ℓ {
        done() -> rel3()
    }
rel3():
    end stop(z_6)
done4():
    case ctx_0 {
        sync(i_19) -> go12()
        run(t_20) -> chk13(t_20)
    }
halt5(z_9: Reason):
    ask task.release(t_8) @ℓ {
        done() -> rel6()
    }
rel6():
    end stop(z_9)
halt7(z_10: Reason):
    ask task.release(t_8) @ℓ {
        done() -> rel8()
    }
rel8():
    end stop(z_10)
rel9():
    end ok()
go10():
    ask task.release(t_8) @ℓ {
        done() -> rel9()
    }
chk11(z_11: &Task):
    plan_12: Empty+Reason = load rt.task_plan(z_11)
    case plan_12 {
        Empty() -> go10()
        Full(r_13) -> halt7(r_13)
    }
go12():
    case ctx_0 {
        sync(i_14) -> go10()
        run(t_15) -> chk11(t_15)
    }
chk13(z_16: &Task):
    plan_17: Empty+Reason = load rt.task_plan(z_16)
    case plan_17 {
        Empty() -> go12()
        Full(r_18) -> halt5(r_18)
    }
failed14(z_22: Fault):
    ask task.release(t_8) @ℓ {
        done() -> rel15()
    }
rel15():
    end fault(z_22)
go16():
    t_8: Task = pure view(z_5)
    ask task.detach(t_8, self_1) @start_listen#func_4 {
        done() -> done4()
        failed(y_21) -> failed14(y_21)
    }
chk17(z_23: &Task):
    plan_24: Empty+Reason = load rt.task_plan(z_23)
    case plan_24 {
        Empty() -> go16()
        Full(r_25) -> halt2(r_25)
    }
failed18(z_29: Fault):
    end fault(z_29)
bad19():
    ask rt.fail.BindingTerminated(start_listen#func_1) @start_listen#func_1 {
        failed(y_30) -> failed20(y_30)
    }
failed20(z_31: Fault):
    end fault(z_31)
ok21():
    old_3: Empty+Range = swap member.script.Maker.bar(self_1, Full(bar_2))
    ask task.start.script.Maker.listen(ctx_0, self_1) @start_listen#func_2 {
        started(y_4) -> started1(y_4)
        failed(y_28) -> failed18(y_28)
    }
}

script.Maker.extends.start_listen(Ctx, script.Maker, Range) -> () {
start0(ctx_0: Ctx, self_1: script.Maker, bar_2: Range):
    ok_7: bool = check depthOk(@rt.depth())
    case ok_7 {
        false() -> bad3()
        true() -> ok5()
    }
ok1():
    end ok()
fault2(z_4: Fault):
    end fault(z_4)
bad3():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_5) -> failed4(y_5)
    }
failed4(z_6: Fault):
    end fault(z_6)
ok5():
    call script.Maker.start_listen(ctx_0, self_1, bar_2) @ℓ {
        ok() -> ok1()
        fault(y_3) -> fault2(y_3)
    }
}
