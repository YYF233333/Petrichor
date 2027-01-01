type Object = class
type MainLoop = class extends Object
type Node = class extends Object
type SceneTree = class extends MainLoop
type script.Probe = class extends Node bound
type Task[R] = class
prim fitsInt(int, int, int) -> bool
storage member.script.Probe.held(script.Probe): Object shared pre @rt.binding_live.script.Probe(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Probe(script.Probe): bool ro shared empty BindingTerminated
storage rt.object_alive(Object): bool ro shared
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request rt.fail.NarrowInt(Site) fails NarrowInt { failed(Fault) fault }
request rt.fail.SignalSourceGone(Site) fails SignalSourceGone { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request task.start.script.Probe.wait_frame(Ctx, script.Probe) borrow [1] yields { started(Task[int]) failed(Fault) fault }
request task.start.script.Probe.wait_ping(Ctx, script.Probe) borrow [1] yields { started(Task[int]) failed(Fault) fault }
request task.detach(Task, script.Probe) borrow [0, 1] { done() failed(Fault) fault }
request task.release(Task) take [0] yields releases { done() }
request value.copy[Object](Object) borrow [0] { done(Object) failed(Fault) fault }
request value.drop[Object](Object) take [0] yields releases { done() }
request task.wait_signal.SceneTree.process_frame(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request task.wait_signal.Node.renamed(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request engine.call.Node.get_tree(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(SceneTree) null(Fault) fault }
request engine.call.Object.notification(Object, int, bool) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed pre fitsInt(#1, -2147483648, 2147483647) else NarrowInt { ok() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Probe.tree_of(Ctx, script.Probe) -> (SceneTree) delta 1 { ok fault stop }
contract script.Probe.extends.tree_of(Ctx, script.Probe) -> (SceneTree) ctx sync final { ok fault }
contract script.Probe.rec(Ctx, script.Probe, int) -> (int) delta 1 { ok fault stop }
contract script.Probe.extends.main(Ctx, script.Probe, int) -> (int) ctx sync final { ok fault }
contract script.Probe._notification(Ctx, script.Probe, int) -> () delta 1 { ok fault stop }
contract script.Probe.extends._notification(Ctx, script.Probe, int) -> () ctx sync final { ok fault }
contract script.Probe.wait_frame(Ctx, script.Probe) -> (int) ctx run final { ok fault stop }
contract script.Probe.start(Ctx, script.Probe) -> () delta 1 { ok fault stop }
contract script.Probe.extends.start(Ctx, script.Probe) -> () ctx sync final { ok fault }
contract script.Probe.start_dropped(Ctx, script.Probe) -> () delta 1 { ok fault stop }
contract script.Probe.extends.start_dropped(Ctx, script.Probe) -> () ctx sync final { ok fault }
contract script.Probe.wait_ping(Ctx, script.Probe) -> (int) ctx run final { ok fault stop }
contract script.Probe.start_ping(Ctx, script.Probe) -> () delta 1 { ok fault stop }
contract script.Probe.extends.start_ping(Ctx, script.Probe) -> () ctx sync final { ok fault }
block script.Probe.tree_of got1 uses [ctx_0, self_1] borrows [z_3 slot]
block script.Probe.tree_of done2 uses [ctx_0, self_1]
block script.Probe.tree_of halt3 uses [z_5, ctx_0] facts [isRun(ctx_0)]
block script.Probe.tree_of rel4 uses [z_6, ctx_0] facts [isRun(ctx_0)]
block script.Probe.tree_of ok5 uses [ctx_0, self_1, z_5]
block script.Probe.tree_of halt6 uses [z_5, ctx_0] facts [isRun(ctx_0)]
block script.Probe.tree_of rel7 uses [z_10, ctx_0] facts [isRun(ctx_0)]
block script.Probe.tree_of halt8 uses [z_5, ctx_0] facts [isRun(ctx_0)]
block script.Probe.tree_of rel9 uses [z_11, ctx_0] facts [isRun(ctx_0)]
block script.Probe.tree_of rel10 uses [z_9]
block script.Probe.tree_of go11 uses [ctx_0, self_1, z_5, z_9]
block script.Probe.tree_of chk12 uses [ctx_0, self_1, z_5, z_9] facts [isRun(ctx_0)]
block script.Probe.tree_of go13 uses [ctx_0, self_1, z_5, z_9]
block script.Probe.tree_of chk14 uses [ctx_0, self_1, z_5, z_9] facts [isRun(ctx_0)]
block script.Probe.tree_of null15 uses [z_5]
block script.Probe.tree_of rel16 uses [z_23]
block script.Probe.tree_of bad17 uses [ctx_0, self_1, z_5, t_7]
block script.Probe.tree_of failed18 uses [z_5]
block script.Probe.tree_of rel19 uses [z_25]
block script.Probe.tree_of ok20 uses [ctx_0, self_1, z_5, t_7] facts [@rt.object_alive(t_7)]
block script.Probe.tree_of go21 uses [ctx_0, self_1, z_5]
block script.Probe.tree_of chk22 uses [ctx_0, self_1, z_5] facts [isRun(ctx_0)]
block script.Probe.tree_of bad24 uses [ctx_0, self_1]
block script.Probe.tree_of bad26 uses [ctx_0, self_1]
block script.Probe.tree_of ok28 uses [ctx_0, self_1] facts [@rt.binding_live.script.Probe(self_1)]
block script.Probe.extends.tree_of ok1 uses [ctx_0, self_1]
block script.Probe.extends.tree_of bad3 uses [ctx_0, self_1]
block script.Probe.extends.tree_of ok5 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Probe.rec out1 uses [ctx_0, self_1, n_2]
block script.Probe.rec true2 uses [ctx_0, self_1, n_2]
block script.Probe.rec false3 uses [ctx_0, self_1, n_2]
block script.Probe.rec ok4 uses [ctx_0, self_1, n_2]
block script.Probe.rec halt5 uses [ctx_0] facts [isRun(ctx_0)]
block script.Probe.rec go6 uses [ctx_0, self_1, n_2, z_6]
block script.Probe.rec chk7 uses [ctx_0, self_1, n_2, z_6] facts [isRun(ctx_0)]
block script.Probe.rec stop9 uses [ctx_0] facts [isRun(ctx_0)]
block script.Probe.rec bad10 uses [ctx_0, self_1, n_2, t_4]
block script.Probe.rec ok12 uses [ctx_0, self_1, n_2, t_4] facts [depthOk(@rt.depth())]
block script.Probe.rec halt13 uses [ctx_0] facts [isRun(ctx_0)]
block script.Probe.rec go14 uses [ctx_0, self_1, n_2, r_21]
block script.Probe.rec chk15 uses [ctx_0, self_1, n_2, r_21] facts [isRun(ctx_0)]
block script.Probe.extends.main ok1 uses [ctx_0, self_1, n_2]
block script.Probe.extends.main bad3 uses [ctx_0, self_1, n_2]
block script.Probe.extends.main ok5 uses [ctx_0, self_1, n_2] facts [depthOk(@rt.depth())]
block script.Probe._notification out1 uses [ctx_0, self_1, what_2]
block script.Probe._notification false2 uses [ctx_0, self_1, what_2]
block script.Probe._notification true3 uses [ctx_0, self_1, what_2]
block script.Probe._notification ok4 uses [ctx_0, self_1, what_2, t_4]
block script.Probe._notification halt5 uses [t_4, ctx_0] facts [isRun(ctx_0)]
block script.Probe._notification rel6 uses [z_6, ctx_0] facts [isRun(ctx_0)]
block script.Probe._notification rel7 uses [ctx_0, self_1, what_2]
block script.Probe._notification go8 uses [ctx_0, self_1, what_2, t_4]
block script.Probe._notification chk9 uses [ctx_0, self_1, what_2, t_4] facts [isRun(ctx_0)]
block script.Probe._notification bad10 uses [ctx_0, self_1, what_2, t_4, t_5]
block script.Probe._notification failed11 uses [t_4]
block script.Probe._notification rel12 uses [z_13]
block script.Probe._notification bad13 uses [ctx_0, self_1, what_2, t_4, t_5]
block script.Probe._notification failed14 uses [t_4]
block script.Probe._notification rel15 uses [z_15]
block script.Probe._notification ok16 uses [ctx_0, self_1, what_2, t_4, t_5] facts [@rt.object_alive(t_4)]
block script.Probe._notification ok17 uses [ctx_0, self_1, what_2, t_4, t_5] facts [@rt.object_alive(t_4), fitsInt(t_5, -2147483648, 2147483647)]
block script.Probe._notification halt18 uses [ctx_0] facts [isRun(ctx_0)]
block script.Probe._notification go19 uses [ctx_0, self_1, what_2]
block script.Probe._notification chk20 uses [ctx_0, self_1, what_2] facts [isRun(ctx_0)]
block script.Probe.extends._notification ok1 uses [ctx_0, self_1, what_2]
block script.Probe.extends._notification bad3 uses [ctx_0, self_1, what_2]
block script.Probe.extends._notification ok5 uses [ctx_0, self_1, what_2] facts [depthOk(@rt.depth())]
block script.Probe.wait_frame got1 uses [ctx_0, self_1] borrows [z_3 slot]
block script.Probe.wait_frame done2 uses [ctx_0, self_1]
block script.Probe.wait_frame halt3 uses [z_5, ctx_0] facts [isRun(ctx_0)]
block script.Probe.wait_frame ok4 uses [ctx_0, self_1, z_5]
block script.Probe.wait_frame halt5 uses [z_5, ctx_0] facts [isRun(ctx_0)]
block script.Probe.wait_frame waiting6 uses [ctx_0, self_1, z_5, t_11]
block script.Probe.wait_frame halt7 uses [z_5, t_11, ctx_0] facts [isRun(ctx_0)]
block script.Probe.wait_frame woke8 uses [ctx_0, self_1, z_5, t_11]
block script.Probe.wait_frame halt9 uses [z_5, t_11, ctx_0] facts [isRun(ctx_0)]
block script.Probe.wait_frame rel10 uses [ctx_0, self_1, z_5, z_15]
block script.Probe.wait_frame halt11 uses [z_5, ctx_0] facts [isRun(ctx_0)]
block script.Probe.wait_frame go12 uses [ctx_0, self_1, z_5]
block script.Probe.wait_frame chk13 uses [ctx_0, self_1, z_5] facts [isRun(ctx_0)]
block script.Probe.wait_frame go14 uses [ctx_0, self_1, z_5, t_11, z_15]
block script.Probe.wait_frame chk15 uses [ctx_0, self_1, z_5, t_11, z_15] facts [isRun(ctx_0)]
block script.Probe.wait_frame stopped16 uses [z_5, t_11]
block script.Probe.wait_frame deep17 uses [ctx_0, self_1, z_5, t_11, z_13]
block script.Probe.wait_frame failed18 uses [z_5, t_11]
block script.Probe.wait_frame halt19 uses [z_5, t_11, ctx_0] facts [isRun(ctx_0)]
block script.Probe.wait_frame go20 uses [ctx_0, self_1, z_5, t_11, z_13]
block script.Probe.wait_frame chk21 uses [ctx_0, self_1, z_5, t_11, z_13] facts [isRun(ctx_0)]
block script.Probe.wait_frame go22 uses [ctx_0, self_1, z_5, t_11, z_13]
block script.Probe.wait_frame chk23 uses [ctx_0, self_1, z_5, t_11, z_13] facts [isRun(ctx_0)]
block script.Probe.wait_frame failed24 uses [z_5, t_11]
block script.Probe.wait_frame bad25 uses [ctx_0, self_1, z_5, t_11]
block script.Probe.wait_frame failed26 uses [z_5, t_11]
block script.Probe.wait_frame ok27 uses [ctx_0, self_1, z_5, t_11] facts [@rt.object_alive(t_11)]
block script.Probe.wait_frame go28 uses [ctx_0, self_1, z_5, z_9]
block script.Probe.wait_frame chk29 uses [ctx_0, self_1, z_5, z_9] facts [isRun(ctx_0)]
block script.Probe.wait_frame null30 uses [z_5]
block script.Probe.wait_frame bad31 uses [ctx_0, self_1, z_5, t_7]
block script.Probe.wait_frame failed32 uses [z_5]
block script.Probe.wait_frame ok33 uses [ctx_0, self_1, z_5, t_7] facts [@rt.object_alive(t_7)]
block script.Probe.wait_frame go34 uses [ctx_0, self_1, z_5]
block script.Probe.wait_frame chk35 uses [ctx_0, self_1, z_5] facts [isRun(ctx_0)]
block script.Probe.wait_frame bad37 uses [ctx_0, self_1]
block script.Probe.wait_frame bad39 uses [ctx_0, self_1]
block script.Probe.wait_frame ok41 uses [ctx_0, self_1] facts [@rt.binding_live.script.Probe(self_1)]
block script.Probe.start started1 uses [ctx_0, self_1]
block script.Probe.start halt2 uses [z_3, ctx_0] facts [isRun(ctx_0)]
block script.Probe.start rel3 uses [z_4, ctx_0] facts [isRun(ctx_0)]
block script.Probe.start done4 uses [ctx_0, self_1, t_6]
block script.Probe.start halt5 uses [t_6, ctx_0] facts [isRun(ctx_0)]
block script.Probe.start rel6 uses [z_7, ctx_0] facts [isRun(ctx_0)]
block script.Probe.start rel7 uses [ctx_0, self_1]
block script.Probe.start halt8 uses [ctx_0] facts [isRun(ctx_0)]
block script.Probe.start go9 uses [ctx_0, self_1]
block script.Probe.start chk10 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Probe.start go11 uses [ctx_0, self_1, t_6]
block script.Probe.start chk12 uses [ctx_0, self_1, t_6] facts [isRun(ctx_0)]
block script.Probe.start failed13 uses [t_6]
block script.Probe.start rel14 uses [z_20]
block script.Probe.start go15 uses [ctx_0, self_1, z_3]
block script.Probe.start chk16 uses [ctx_0, self_1, z_3] facts [isRun(ctx_0)]
block script.Probe.extends.start ok1 uses [ctx_0, self_1]
block script.Probe.extends.start bad3 uses [ctx_0, self_1]
block script.Probe.extends.start ok5 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Probe.start_dropped started1 uses [ctx_0, self_1]
block script.Probe.start_dropped halt2 uses [z_3, ctx_0] facts [isRun(ctx_0)]
block script.Probe.start_dropped rel3 uses [z_4, ctx_0] facts [isRun(ctx_0)]
block script.Probe.start_dropped rel4 uses [ctx_0, self_1]
block script.Probe.start_dropped halt5 uses [ctx_0] facts [isRun(ctx_0)]
block script.Probe.start_dropped go6 uses [ctx_0, self_1]
block script.Probe.start_dropped chk7 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Probe.start_dropped go8 uses [ctx_0, self_1, z_3]
block script.Probe.start_dropped chk9 uses [ctx_0, self_1, z_3] facts [isRun(ctx_0)]
block script.Probe.extends.start_dropped ok1 uses [ctx_0, self_1]
block script.Probe.extends.start_dropped bad3 uses [ctx_0, self_1]
block script.Probe.extends.start_dropped ok5 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Probe.wait_ping waiting1 uses [ctx_0, self_1, t_2]
block script.Probe.wait_ping halt2 uses [t_2, ctx_0] facts [isRun(ctx_0)]
block script.Probe.wait_ping woke3 uses [ctx_0, self_1, t_2]
block script.Probe.wait_ping halt4 uses [t_2, ctx_0] facts [isRun(ctx_0)]
block script.Probe.wait_ping rel5 uses [ctx_0, self_1, z_6]
block script.Probe.wait_ping halt6 uses [ctx_0] facts [isRun(ctx_0)]
block script.Probe.wait_ping go7 uses [ctx_0, self_1]
block script.Probe.wait_ping chk8 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Probe.wait_ping go9 uses [ctx_0, self_1, t_2, z_6]
block script.Probe.wait_ping chk10 uses [ctx_0, self_1, t_2, z_6] facts [isRun(ctx_0)]
block script.Probe.wait_ping stopped11 uses [t_2]
block script.Probe.wait_ping deep12 uses [ctx_0, self_1, t_2, z_4]
block script.Probe.wait_ping failed13 uses [t_2]
block script.Probe.wait_ping halt14 uses [t_2, ctx_0] facts [isRun(ctx_0)]
block script.Probe.wait_ping go15 uses [ctx_0, self_1, t_2, z_4]
block script.Probe.wait_ping chk16 uses [ctx_0, self_1, t_2, z_4] facts [isRun(ctx_0)]
block script.Probe.wait_ping go17 uses [ctx_0, self_1, t_2, z_4]
block script.Probe.wait_ping chk18 uses [ctx_0, self_1, t_2, z_4] facts [isRun(ctx_0)]
block script.Probe.wait_ping failed19 uses [t_2]
block script.Probe.wait_ping bad20 uses [ctx_0, self_1, t_2]
block script.Probe.wait_ping failed21 uses [t_2]
block script.Probe.wait_ping ok22 uses [ctx_0, self_1, t_2] facts [@rt.object_alive(t_2)]
block script.Probe.start_ping started1 uses [ctx_0, self_1]
block script.Probe.start_ping halt2 uses [z_3, ctx_0] facts [isRun(ctx_0)]
block script.Probe.start_ping rel3 uses [z_4, ctx_0] facts [isRun(ctx_0)]
block script.Probe.start_ping done4 uses [ctx_0, self_1, t_6]
block script.Probe.start_ping halt5 uses [t_6, ctx_0] facts [isRun(ctx_0)]
block script.Probe.start_ping rel6 uses [z_7, ctx_0] facts [isRun(ctx_0)]
block script.Probe.start_ping rel7 uses [ctx_0, self_1]
block script.Probe.start_ping halt8 uses [ctx_0] facts [isRun(ctx_0)]
block script.Probe.start_ping go9 uses [ctx_0, self_1]
block script.Probe.start_ping chk10 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Probe.start_ping go11 uses [ctx_0, self_1, t_6]
block script.Probe.start_ping chk12 uses [ctx_0, self_1, t_6] facts [isRun(ctx_0)]
block script.Probe.start_ping failed13 uses [t_6]
block script.Probe.start_ping rel14 uses [z_20]
block script.Probe.start_ping go15 uses [ctx_0, self_1, z_3]
block script.Probe.start_ping chk16 uses [ctx_0, self_1, z_3] facts [isRun(ctx_0)]
block script.Probe.extends.start_ping ok1 uses [ctx_0, self_1]
block script.Probe.extends.start_ping bad3 uses [ctx_0, self_1]
block script.Probe.extends.start_ping ok5 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]

script.Probe.tree_of(Ctx, script.Probe) -> (SceneTree) {
start0(ctx_0: Ctx, self_1: script.Probe):
    ok_39: bool = check @rt.binding_live.script.Probe(self_1)
    case ok_39 {
        false() -> bad26()
        true() -> ok28()
    }
got1(z_3: &Object):
    ask value.copy[Object](z_3) @ℓ {
        done(y_4) -> done2(y_4)
        failed(y_32) -> failed23(y_32)
    }
done2(z_5: Object):
    case ctx_0 {
        sync(i_30) -> go21()
        run(t_31) -> chk22(t_31)
    }
halt3(z_6: Reason):
    ask value.drop[Object](z_5) @ℓ {
        done() -> rel4()
    }
rel4():
    end stop(z_6)
ok5(z_9: SceneTree):
    case ctx_0 {
        sync(i_20) -> go13()
        run(t_21) -> chk14(t_21)
    }
halt6(z_10: Reason):
    ask value.drop[Object](z_5) @ℓ {
        done() -> rel7()
    }
rel7():
    end stop(z_10)
halt8(z_11: Reason):
    ask value.drop[Object](z_5) @ℓ {
        done() -> rel9()
    }
rel9():
    end stop(z_11)
rel10():
    end ok(z_9)
go11():
    ask value.drop[Object](z_5) @ℓ {
        done() -> rel10()
    }
chk12(z_12: &Task):
    plan_13: Empty+Reason = load rt.task_plan(z_12)
    case plan_13 {
        Empty() -> go11()
        Full(r_14) -> halt8(r_14)
    }
go13():
    case ctx_0 {
        sync(i_15) -> go11()
        run(t_16) -> chk12(t_16)
    }
chk14(z_17: &Task):
    plan_18: Empty+Reason = load rt.task_plan(z_17)
    case plan_18 {
        Empty() -> go13()
        Full(r_19) -> halt6(r_19)
    }
null15(z_23: Fault):
    ask value.drop[Object](z_5) @ℓ {
        done() -> rel16()
    }
rel16():
    end fault(z_23)
bad17():
    ask rt.fail.ObjectFreed(tree_of#func_2) @tree_of#func_2 {
        failed(y_24) -> failed18(y_24)
    }
failed18(z_25: Fault):
    ask value.drop[Object](z_5) @ℓ {
        done() -> rel19()
    }
rel19():
    end fault(z_25)
ok20():
    ask engine.call.Node.get_tree(t_7) @tree_of#func_2 {
        ok(y_8) -> ok5(y_8)
        null(y_22) -> null15(y_22)
    }
go21():
    t_7: Node = pure view(self_1)
    ok_26: bool = check @rt.object_alive(t_7)
    case ok_26 {
        false() -> bad17()
        true() -> ok20()
    }
chk22(z_27: &Task):
    plan_28: Empty+Reason = load rt.task_plan(z_27)
    case plan_28 {
        Empty() -> go21()
        Full(r_29) -> halt3(r_29)
    }
failed23(z_33: Fault):
    end fault(z_33)
bad24():
    ask rt.fail.SlotEmpty(ℓ) @ℓ {
        failed(y_34) -> failed25(y_34)
    }
failed25(z_35: Fault):
    end fault(z_35)
bad26():
    ask rt.fail.BindingTerminated(ℓ) @ℓ {
        failed(y_37) -> failed27(y_37)
    }
failed27(z_38: Fault):
    end fault(z_38)
ok28():
    t_2: Empty+&Object = load member.script.Probe.held(self_1)
    case t_2 {
        Empty() -> bad24()
        Full(o_36) -> got1(o_36)
    }
}

script.Probe.extends.tree_of(Ctx, script.Probe) -> (SceneTree) {
start0(ctx_0: Ctx, self_1: script.Probe):
    ok_8: bool = check depthOk(@rt.depth())
    case ok_8 {
        false() -> bad3()
        true() -> ok5()
    }
ok1(z_3: SceneTree):
    end ok(z_3)
fault2(z_5: Fault):
    end fault(z_5)
bad3():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    end fault(z_7)
ok5():
    call script.Probe.tree_of(ctx_0, self_1) @ℓ {
        ok(y_2) -> ok1(y_2)
        fault(y_4) -> fault2(y_4)
    }
}

script.Probe.rec(Ctx, script.Probe, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.Probe, n_2: int):
    t_3: bool = pure leInt(n_2, 0)
    case t_3 {
        true() -> true2()
        false() -> false3()
    }
out1(r_21: int):
    case ctx_0 {
        sync(i_26) -> go14()
        run(t_27) -> chk15(t_27)
    }
true2():
    jump out1(1)
false3():
    t_4: int = pure subInt(n_2, 1)
    ok_20: bool = check depthOk(@rt.depth())
    case ok_20 {
        false() -> bad10()
        true() -> ok12()
    }
ok4(z_6: int):
    case ctx_0 {
        sync(i_12) -> go6()
        run(t_13) -> chk7(t_13)
    }
halt5(z_7: Reason):
    end stop(z_7)
go6():
    t_8: int = pure addInt(z_6, 1)
    jump out1(t_8)
chk7(z_9: &Task):
    plan_10: Empty+Reason = load rt.task_plan(z_9)
    case plan_10 {
        Empty() -> go6()
        Full(r_11) -> halt5(r_11)
    }
fault8(z_15: Fault):
    end fault(z_15)
stop9(z_17: Reason):
    end stop(z_17)
bad10():
    ask rt.fail.CallDepth(rec#func_3) @rec#func_3 {
        failed(y_18) -> failed11(y_18)
    }
failed11(z_19: Fault):
    end fault(z_19)
ok12():
    call script.Probe.rec(ctx_0, self_1, t_4) @rec#func_3 {
        ok(y_5) -> ok4(y_5)
        fault(y_14) -> fault8(y_14)
        stop(y_16) -> stop9(y_16)
    }
halt13(z_22: Reason):
    end stop(z_22)
go14():
    end ok(r_21)
chk15(z_23: &Task):
    plan_24: Empty+Reason = load rt.task_plan(z_23)
    case plan_24 {
        Empty() -> go14()
        Full(r_25) -> halt13(r_25)
    }
}

script.Probe.extends.main(Ctx, script.Probe, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.Probe, n_2: int):
    ok_9: bool = check depthOk(@rt.depth())
    case ok_9 {
        false() -> bad3()
        true() -> ok5()
    }
ok1(z_4: int):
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
    call script.Probe.rec(ctx_0, self_1, n_2) @ℓ {
        ok(y_3) -> ok1(y_3)
        fault(y_5) -> fault2(y_5)
    }
}

script.Probe._notification(Ctx, script.Probe, int) -> () {
start0(ctx_0: Ctx, self_1: script.Probe, what_2: int):
    t_3: bool = pure ltInt(100000, what_2)
    case t_3 {
        false() -> false2()
        true() -> true3()
    }
out1():
    case ctx_0 {
        sync(i_22) -> go19()
        run(t_23) -> chk20(t_23)
    }
false2():
    jump out1()
true3():
    t_4: Object = pure view(self_1)
    t_5: int = pure subInt(what_2, 1)
    ok_17: bool = check @rt.object_alive(t_4)
    case ok_17 {
        false() -> bad10()
        true() -> ok16()
    }
ok4():
    case ctx_0 {
        sync(i_10) -> go8()
        run(t_11) -> chk9(t_11)
    }
halt5(z_6: Reason):
    ask value.drop[Object](t_4) @ℓ {
        done() -> rel6()
    }
rel6():
    end stop(z_6)
rel7():
    jump out1()
go8():
    ask value.drop[Object](t_4) @ℓ {
        done() -> rel7()
    }
chk9(z_7: &Task):
    plan_8: Empty+Reason = load rt.task_plan(z_7)
    case plan_8 {
        Empty() -> go8()
        Full(r_9) -> halt5(r_9)
    }
bad10():
    ask rt.fail.ObjectFreed(_notification#func_4) @_notification#func_4 {
        failed(y_12) -> failed11(y_12)
    }
failed11(z_13: Fault):
    ask value.drop[Object](t_4) @ℓ {
        done() -> rel12()
    }
rel12():
    end fault(z_13)
bad13():
    ask rt.fail.NarrowInt(_notification#func_4) @_notification#func_4 {
        failed(y_14) -> failed14(y_14)
    }
failed14(z_15: Fault):
    ask value.drop[Object](t_4) @ℓ {
        done() -> rel15()
    }
rel15():
    end fault(z_15)
ok16():
    ok_16: bool = check fitsInt(t_5, -2147483648, 2147483647)
    case ok_16 {
        false() -> bad13()
        true() -> ok17()
    }
ok17():
    ask engine.call.Object.notification(t_4, t_5, false) @_notification#func_4 {
        ok() -> ok4()
    }
halt18(z_18: Reason):
    end stop(z_18)
go19():
    end ok()
chk20(z_19: &Task):
    plan_20: Empty+Reason = load rt.task_plan(z_19)
    case plan_20 {
        Empty() -> go19()
        Full(r_21) -> halt18(r_21)
    }
}

script.Probe.extends._notification(Ctx, script.Probe, int) -> () {
start0(ctx_0: Ctx, self_1: script.Probe, what_2: int):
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
    call script.Probe._notification(ctx_0, self_1, what_2) @ℓ {
        ok() -> ok1()
        fault(y_3) -> fault2(y_3)
    }
}

script.Probe.wait_frame(Ctx, script.Probe) -> (int) {
start0(ctx_0: Ctx, self_1: script.Probe):
    ok_71: bool = check @rt.binding_live.script.Probe(self_1)
    case ok_71 {
        false() -> bad39()
        true() -> ok41()
    }
got1(z_3: &Object):
    ask value.copy[Object](z_3) @ℓ {
        done(y_4) -> done2(y_4)
        failed(y_64) -> failed36(y_64)
    }
done2(z_5: Object):
    case ctx_0 {
        sync(i_62) -> go34()
        run(t_63) -> chk35(t_63)
    }
halt3(z_6: Reason):
    end stop(z_6) hand(z_5)
ok4(z_9: SceneTree):
    case ctx_0 {
        sync(i_52) -> go28()
        run(t_53) -> chk29(t_53)
    }
halt5(z_10: Reason):
    end stop(z_10) hand(z_5)
waiting6(z_13: Ticket[()]):
    case ctx_0 {
        sync(i_42) -> go22()
        run(t_43) -> chk23(t_43)
    }
halt7(z_14: Reason):
    end stop(z_14) hand(z_5, t_11)
woke8(z_15: ()):
    case ctx_0 {
        sync(i_26) -> go14()
        run(t_27) -> chk15(t_27)
    }
halt9(z_16: Reason):
    end stop(z_16) hand(z_5, t_11)
rel10():
    case ctx_0 {
        sync(i_21) -> go12()
        run(t_22) -> chk13(t_22)
    }
halt11(z_17: Reason):
    end stop(z_17) hand(z_5)
go12():
    end ok(1) hand(z_5)
chk13(z_18: &Task):
    plan_19: Empty+Reason = load rt.task_plan(z_18)
    case plan_19 {
        Empty() -> go12()
        Full(r_20) -> halt11(r_20)
    }
go14():
    ask value.drop[Object](t_11) @ℓ {
        done() -> rel10()
    }
chk15(z_23: &Task):
    plan_24: Empty+Reason = load rt.task_plan(z_23)
    case plan_24 {
        Empty() -> go14()
        Full(r_25) -> halt9(r_25)
    }
stopped16(z_28: Reason):
    end stop(z_28) hand(z_5, t_11)
deep17():
    ask rt.fail.CallDepth(wait_frame#func_5) @wait_frame#func_5 {
        failed(y_29) -> failed18(y_29)
    }
failed18(z_30: Fault):
    end fault(z_30) hand(z_5, t_11)
halt19(z_33: Reason):
    end stop(z_33) hand(z_5, t_11)
go20():
    park z_13 {
        resume(v_31) -> woke8(v_31),
        stop(why_32) -> stopped16(why_32),
        deep -> deep17()
    }
chk21(z_34: &Task):
    plan_35: Empty+Reason = load rt.task_plan(z_34)
    case plan_35 {
        Empty() -> go20()
        Full(r_36) -> halt19(r_36)
    }
go22():
    case ctx_0 {
        sync(i_37) -> go20()
        run(t_38) -> chk21(t_38)
    }
chk23(z_39: &Task):
    plan_40: Empty+Reason = load rt.task_plan(z_39)
    case plan_40 {
        Empty() -> go22()
        Full(r_41) -> halt7(r_41)
    }
failed24(z_45: Fault):
    end fault(z_45) hand(z_5, t_11)
bad25():
    ask rt.fail.SignalSourceGone(wait_frame#func_4) @wait_frame#func_4 {
        failed(y_46) -> failed26(y_46)
    }
failed26(z_47: Fault):
    end fault(z_47) hand(z_5, t_11)
ok27():
    ask task.wait_signal.SceneTree.process_frame(t_11) @wait_frame#func_4 {
        waiting(y_12) -> waiting6(y_12)
        failed(y_44) -> failed24(y_44)
    }
go28():
    t_11: Object = pure view(z_9)
    ok_48: bool = check @rt.object_alive(t_11)
    case ok_48 {
        false() -> bad25()
        true() -> ok27()
    }
chk29(z_49: &Task):
    plan_50: Empty+Reason = load rt.task_plan(z_49)
    case plan_50 {
        Empty() -> go28()
        Full(r_51) -> halt5(r_51)
    }
null30(z_55: Fault):
    end fault(z_55) hand(z_5)
bad31():
    ask rt.fail.ObjectFreed(wait_frame#func_2) @wait_frame#func_2 {
        failed(y_56) -> failed32(y_56)
    }
failed32(z_57: Fault):
    end fault(z_57) hand(z_5)
ok33():
    ask engine.call.Node.get_tree(t_7) @wait_frame#func_2 {
        ok(y_8) -> ok4(y_8)
        null(y_54) -> null30(y_54)
    }
go34():
    t_7: Node = pure view(self_1)
    ok_58: bool = check @rt.object_alive(t_7)
    case ok_58 {
        false() -> bad31()
        true() -> ok33()
    }
chk35(z_59: &Task):
    plan_60: Empty+Reason = load rt.task_plan(z_59)
    case plan_60 {
        Empty() -> go34()
        Full(r_61) -> halt3(r_61)
    }
failed36(z_65: Fault):
    end fault(z_65)
bad37():
    ask rt.fail.SlotEmpty(ℓ) @ℓ {
        failed(y_66) -> failed38(y_66)
    }
failed38(z_67: Fault):
    end fault(z_67)
bad39():
    ask rt.fail.BindingTerminated(ℓ) @ℓ {
        failed(y_69) -> failed40(y_69)
    }
failed40(z_70: Fault):
    end fault(z_70)
ok41():
    t_2: Empty+&Object = load member.script.Probe.held(self_1)
    case t_2 {
        Empty() -> bad37()
        Full(o_68) -> got1(o_68)
    }
}

script.Probe.start(Ctx, script.Probe) -> () {
start0(ctx_0: Ctx, self_1: script.Probe):
    ask task.start.script.Probe.wait_frame(ctx_0, self_1) @start#func_1 {
        started(y_2) -> started1(y_2)
        failed(y_26) -> failed17(y_26)
    }
started1(z_3: Task[int]):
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
    ask task.detach(t_6, self_1) @start#func_3 {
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

script.Probe.extends.start(Ctx, script.Probe) -> () {
start0(ctx_0: Ctx, self_1: script.Probe):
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
    call script.Probe.start(ctx_0, self_1) @ℓ {
        ok() -> ok1()
        fault(y_2) -> fault2(y_2)
    }
}

script.Probe.start_dropped(Ctx, script.Probe) -> () {
start0(ctx_0: Ctx, self_1: script.Probe):
    ask task.start.script.Probe.wait_frame(ctx_0, self_1) @start_dropped#func_1 {
        started(y_2) -> started1(y_2)
        failed(y_18) -> failed10(y_18)
    }
started1(z_3: Task[int]):
    case ctx_0 {
        sync(i_16) -> go8()
        run(t_17) -> chk9(t_17)
    }
halt2(z_4: Reason):
    o_5: Task = pure view(z_3)
    ask task.release(o_5) @ℓ {
        done() -> rel3()
    }
rel3():
    end stop(z_4)
rel4():
    case ctx_0 {
        sync(i_11) -> go6()
        run(t_12) -> chk7(t_12)
    }
halt5(z_7: Reason):
    end stop(z_7)
go6():
    end ok()
chk7(z_8: &Task):
    plan_9: Empty+Reason = load rt.task_plan(z_8)
    case plan_9 {
        Empty() -> go6()
        Full(r_10) -> halt5(r_10)
    }
go8():
    t_6: Task = pure view(z_3)
    ask task.release(t_6) @ℓ {
        done() -> rel4()
    }
chk9(z_13: &Task):
    plan_14: Empty+Reason = load rt.task_plan(z_13)
    case plan_14 {
        Empty() -> go8()
        Full(r_15) -> halt2(r_15)
    }
failed10(z_19: Fault):
    end fault(z_19)
}

script.Probe.extends.start_dropped(Ctx, script.Probe) -> () {
start0(ctx_0: Ctx, self_1: script.Probe):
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
    call script.Probe.start_dropped(ctx_0, self_1) @ℓ {
        ok() -> ok1()
        fault(y_2) -> fault2(y_2)
    }
}

script.Probe.wait_ping(Ctx, script.Probe) -> (int) {
start0(ctx_0: Ctx, self_1: script.Probe):
    t_2: Object = pure view(self_1)
    ok_39: bool = check @rt.object_alive(t_2)
    case ok_39 {
        false() -> bad20()
        true() -> ok22()
    }
waiting1(z_4: Ticket[()]):
    case ctx_0 {
        sync(i_33) -> go17()
        run(t_34) -> chk18(t_34)
    }
halt2(z_5: Reason):
    end stop(z_5) hand(t_2)
woke3(z_6: ()):
    case ctx_0 {
        sync(i_17) -> go9()
        run(t_18) -> chk10(t_18)
    }
halt4(z_7: Reason):
    end stop(z_7) hand(t_2)
rel5():
    case ctx_0 {
        sync(i_12) -> go7()
        run(t_13) -> chk8(t_13)
    }
halt6(z_8: Reason):
    end stop(z_8)
go7():
    end ok(2)
chk8(z_9: &Task):
    plan_10: Empty+Reason = load rt.task_plan(z_9)
    case plan_10 {
        Empty() -> go7()
        Full(r_11) -> halt6(r_11)
    }
go9():
    ask value.drop[Object](t_2) @ℓ {
        done() -> rel5()
    }
chk10(z_14: &Task):
    plan_15: Empty+Reason = load rt.task_plan(z_14)
    case plan_15 {
        Empty() -> go9()
        Full(r_16) -> halt4(r_16)
    }
stopped11(z_19: Reason):
    end stop(z_19) hand(t_2)
deep12():
    ask rt.fail.CallDepth(wait_ping#func_3) @wait_ping#func_3 {
        failed(y_20) -> failed13(y_20)
    }
failed13(z_21: Fault):
    end fault(z_21) hand(t_2)
halt14(z_24: Reason):
    end stop(z_24) hand(t_2)
go15():
    park z_4 {
        resume(v_22) -> woke3(v_22),
        stop(why_23) -> stopped11(why_23),
        deep -> deep12()
    }
chk16(z_25: &Task):
    plan_26: Empty+Reason = load rt.task_plan(z_25)
    case plan_26 {
        Empty() -> go15()
        Full(r_27) -> halt14(r_27)
    }
go17():
    case ctx_0 {
        sync(i_28) -> go15()
        run(t_29) -> chk16(t_29)
    }
chk18(z_30: &Task):
    plan_31: Empty+Reason = load rt.task_plan(z_30)
    case plan_31 {
        Empty() -> go17()
        Full(r_32) -> halt2(r_32)
    }
failed19(z_36: Fault):
    end fault(z_36) hand(t_2)
bad20():
    ask rt.fail.SignalSourceGone(wait_ping#func_2) @wait_ping#func_2 {
        failed(y_37) -> failed21(y_37)
    }
failed21(z_38: Fault):
    end fault(z_38) hand(t_2)
ok22():
    ask task.wait_signal.Node.renamed(t_2) @wait_ping#func_2 {
        waiting(y_3) -> waiting1(y_3)
        failed(y_35) -> failed19(y_35)
    }
}

script.Probe.start_ping(Ctx, script.Probe) -> () {
start0(ctx_0: Ctx, self_1: script.Probe):
    ask task.start.script.Probe.wait_ping(ctx_0, self_1) @start_ping#func_1 {
        started(y_2) -> started1(y_2)
        failed(y_26) -> failed17(y_26)
    }
started1(z_3: Task[int]):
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
    ask task.detach(t_6, self_1) @start_ping#func_3 {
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

script.Probe.extends.start_ping(Ctx, script.Probe) -> () {
start0(ctx_0: Ctx, self_1: script.Probe):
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
    call script.Probe.start_ping(ctx_0, self_1) @ℓ {
        ok() -> ok1()
        fault(y_2) -> fault2(y_2)
    }
}
