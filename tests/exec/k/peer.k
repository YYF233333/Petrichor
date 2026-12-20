type Object = class
type Node = class extends Object
type script.Peer = class extends Node
type Task[R] = class
storage member.script.Peer.n(script.Peer): int shared pre @rt.binding_live(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live(script.Peer): bool ro shared
storage rt.object_alive(Object): bool ro shared
storage rt.depth(): int ro
storage rt.task_plan(Task): Reason ro shared
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request rt.fail.SignalSourceGone(Site) fails SignalSourceGone { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request task.release(Task) take [0] yields releases { done() }
request engine.call.Object.notification(Object, int, bool) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok() }
request task.wait_signal.Node.ready(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request task.wait_signal.Resource.changed(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request task.start.script.Peer.watch(Ctx, script.Peer, Object, Node) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.start.script.Peer.child(Ctx, Object) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.start.script.Peer.linger(Ctx, script.Peer, Object, Object) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.detach(Task, script.Peer) borrow [0, 1] { done() failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Peer.init.n(Ctx, script.Peer) -> (int) delta 1 { ok fault stop }
contract script.Peer.create(Ctx, script.Peer) -> () ctx sync final { ok fault }
contract script.Peer.poke(Ctx, script.Peer, Object) -> (int) delta 1 { ok fault stop }
contract script.Peer.host.poke(Ctx, script.Peer, Object) -> (int) ctx sync final { ok fault }
contract script.Peer.ping(Ctx, script.Peer, Object, Object) -> () delta 1 { ok fault stop }
contract script.Peer.host.ping(Ctx, script.Peer, Object, Object) -> () ctx sync final { ok fault }
contract script.Peer.watch(Ctx, script.Peer, Object, Node) -> () ctx run final { ok fault stop }
contract script.Peer.start_watch(Ctx, script.Peer, Object, Node) -> () delta 1 { ok fault stop }
contract script.Peer.host.start_watch(Ctx, script.Peer, Object, Node) -> () ctx sync final { ok fault }
contract script.Peer.child(Ctx, Object) -> () ctx run final { ok fault stop }
contract script.Peer.linger(Ctx, script.Peer, Object, Object) -> () ctx run final { ok fault stop }
contract script.Peer.start_linger(Ctx, script.Peer, Object, Object) -> () delta 1 { ok fault stop }
contract script.Peer.host.start_linger(Ctx, script.Peer, Object, Object) -> () ctx sync final { ok fault }
contract script.Peer.dive(Ctx, script.Peer, int, Object) -> () delta 1 { ok fault stop }
contract script.Peer.host.dive(Ctx, script.Peer, int, Object) -> () ctx sync final { ok fault }
block script.Peer.init.n halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.init.n go2 uses [ctx_0, self_1]
block script.Peer.init.n chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Peer.create ok1 uses [ctx_0, self_1]
block script.Peer.create bad2 uses [ctx_0, self_1, z_3]
block script.Peer.create ok4 uses [ctx_0, self_1, z_3] facts [@rt.binding_live(self_1)]
block script.Peer.create bad6 uses [ctx_0, self_1]
block script.Peer.create ok8 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Peer.poke ok1 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.poke got3 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke halt4 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.poke go5 uses [ctx_0, self_1, pinger_2, z_5]
block script.Peer.poke chk6 uses [ctx_0, self_1, pinger_2, z_5] facts [isRun(ctx_0)]
block script.Peer.poke bad7 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke bad9 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke ok11 uses [ctx_0, self_1, pinger_2] facts [@rt.binding_live(self_1)]
block script.Peer.poke go12 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke chk13 uses [ctx_0, self_1, pinger_2] facts [isRun(ctx_0)]
block script.Peer.poke bad14 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke ok16 uses [ctx_0, self_1, pinger_2] facts [@rt.object_alive(pinger_2)]
block script.Peer.host.poke ok1 uses [ctx_0, self_1, pinger_2]
block script.Peer.host.poke bad3 uses [ctx_0, self_1, pinger_2]
block script.Peer.host.poke ok5 uses [ctx_0, self_1, pinger_2] facts [depthOk(@rt.depth())]
block script.Peer.ping ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.ping halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.ping ok3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.ping halt4 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.ping halt5 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.ping go6 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.ping chk7 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Peer.ping go8 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.ping chk9 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Peer.ping bad10 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.ping ok12 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.object_alive(other_3)]
block script.Peer.ping go13 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.ping chk14 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Peer.ping bad15 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.ping ok17 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.object_alive(pinger_2)]
block script.Peer.host.ping ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.host.ping bad3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.host.ping ok5 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Peer.watch ok1 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.watch halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.watch waiting3 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.watch halt4 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.watch woke5 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.watch halt6 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.watch halt7 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.watch go8 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.watch chk9 uses [ctx_0, self_1, pinger_2, src_3] facts [isRun(ctx_0)]
block script.Peer.watch go10 uses [ctx_0, self_1, pinger_2, src_3, z_9]
block script.Peer.watch chk11 uses [ctx_0, self_1, pinger_2, src_3, z_9] facts [isRun(ctx_0)]
block script.Peer.watch deep13 uses [ctx_0, self_1, pinger_2, src_3, z_7]
block script.Peer.watch halt15 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.watch go16 uses [ctx_0, self_1, pinger_2, src_3, z_7]
block script.Peer.watch chk17 uses [ctx_0, self_1, pinger_2, src_3, z_7] facts [isRun(ctx_0)]
block script.Peer.watch go18 uses [ctx_0, self_1, pinger_2, src_3, z_7]
block script.Peer.watch chk19 uses [ctx_0, self_1, pinger_2, src_3, z_7] facts [isRun(ctx_0)]
block script.Peer.watch bad21 uses [ctx_0, self_1, pinger_2, src_3, t_5]
block script.Peer.watch ok23 uses [ctx_0, self_1, pinger_2, src_3, t_5] facts [@rt.object_alive(t_5)]
block script.Peer.watch go24 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.watch chk25 uses [ctx_0, self_1, pinger_2, src_3] facts [isRun(ctx_0)]
block script.Peer.watch bad26 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.watch ok28 uses [ctx_0, self_1, pinger_2, src_3] facts [@rt.object_alive(pinger_2)]
block script.Peer.start_watch started1 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.start_watch halt2 uses [z_5, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_watch rel3 uses [z_6, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_watch done4 uses [ctx_0, self_1, pinger_2, src_3, t_8]
block script.Peer.start_watch halt5 uses [t_8, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_watch rel6 uses [z_9, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_watch rel7 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.start_watch halt8 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_watch go9 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.start_watch chk10 uses [ctx_0, self_1, pinger_2, src_3] facts [isRun(ctx_0)]
block script.Peer.start_watch go11 uses [ctx_0, self_1, pinger_2, src_3, t_8]
block script.Peer.start_watch chk12 uses [ctx_0, self_1, pinger_2, src_3, t_8] facts [isRun(ctx_0)]
block script.Peer.start_watch failed13 uses [t_8]
block script.Peer.start_watch rel14 uses [z_22]
block script.Peer.start_watch go15 uses [ctx_0, self_1, pinger_2, src_3, z_5]
block script.Peer.start_watch chk16 uses [ctx_0, self_1, pinger_2, src_3, z_5] facts [isRun(ctx_0)]
block script.Peer.host.start_watch ok1 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.host.start_watch bad3 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.host.start_watch ok5 uses [ctx_0, self_1, pinger_2, src_3] facts [depthOk(@rt.depth())]
block script.Peer.child waiting1 uses [ctx_0, src_1]
block script.Peer.child halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.child woke3 uses [ctx_0, src_1]
block script.Peer.child halt4 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.child halt5 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.child go6 uses [ctx_0, src_1]
block script.Peer.child chk7 uses [ctx_0, src_1] facts [isRun(ctx_0)]
block script.Peer.child go8 uses [ctx_0, src_1, z_5]
block script.Peer.child chk9 uses [ctx_0, src_1, z_5] facts [isRun(ctx_0)]
block script.Peer.child deep11 uses [ctx_0, src_1, z_3]
block script.Peer.child halt13 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.child go14 uses [ctx_0, src_1, z_3]
block script.Peer.child chk15 uses [ctx_0, src_1, z_3] facts [isRun(ctx_0)]
block script.Peer.child go16 uses [ctx_0, src_1, z_3]
block script.Peer.child chk17 uses [ctx_0, src_1, z_3] facts [isRun(ctx_0)]
block script.Peer.child bad19 uses [ctx_0, src_1]
block script.Peer.child ok21 uses [ctx_0, src_1] facts [@rt.object_alive(src_1)]
block script.Peer.linger started1 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.linger halt2 uses [z_5, ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger waiting3 uses [ctx_0, self_1, pinger_2, src_3, t_7]
block script.Peer.linger halt4 uses [t_7, ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger woke5 uses [ctx_0, self_1, pinger_2, src_3, t_7]
block script.Peer.linger halt6 uses [t_7, ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger ok7 uses [ctx_0, self_1, pinger_2, src_3, t_7]
block script.Peer.linger halt8 uses [t_7, ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger rel9 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.linger halt10 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger go11 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.linger chk12 uses [ctx_0, self_1, pinger_2, src_3] facts [isRun(ctx_0)]
block script.Peer.linger go13 uses [ctx_0, self_1, pinger_2, src_3, t_7]
block script.Peer.linger chk14 uses [ctx_0, self_1, pinger_2, src_3, t_7] facts [isRun(ctx_0)]
block script.Peer.linger bad15 uses [ctx_0, self_1, pinger_2, src_3, t_7]
block script.Peer.linger failed16 uses [t_7]
block script.Peer.linger ok17 uses [ctx_0, self_1, pinger_2, src_3, t_7] facts [@rt.object_alive(pinger_2)]
block script.Peer.linger go18 uses [ctx_0, self_1, pinger_2, src_3, t_7, z_11]
block script.Peer.linger chk19 uses [ctx_0, self_1, pinger_2, src_3, t_7, z_11] facts [isRun(ctx_0)]
block script.Peer.linger stopped20 uses [t_7]
block script.Peer.linger deep21 uses [ctx_0, self_1, pinger_2, src_3, t_7, z_9]
block script.Peer.linger failed22 uses [t_7]
block script.Peer.linger halt23 uses [t_7, ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger go24 uses [ctx_0, self_1, pinger_2, src_3, t_7, z_9]
block script.Peer.linger chk25 uses [ctx_0, self_1, pinger_2, src_3, t_7, z_9] facts [isRun(ctx_0)]
block script.Peer.linger go26 uses [ctx_0, self_1, pinger_2, src_3, t_7, z_9]
block script.Peer.linger chk27 uses [ctx_0, self_1, pinger_2, src_3, t_7, z_9] facts [isRun(ctx_0)]
block script.Peer.linger failed28 uses [t_7]
block script.Peer.linger bad29 uses [ctx_0, self_1, pinger_2, src_3, t_7]
block script.Peer.linger failed30 uses [t_7]
block script.Peer.linger ok31 uses [ctx_0, self_1, pinger_2, src_3, t_7] facts [@rt.object_alive(pinger_2)]
block script.Peer.linger go32 uses [ctx_0, self_1, pinger_2, src_3, z_5]
block script.Peer.linger chk33 uses [ctx_0, self_1, pinger_2, src_3, z_5] facts [isRun(ctx_0)]
block script.Peer.start_linger started1 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.start_linger halt2 uses [z_5, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_linger rel3 uses [z_6, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_linger done4 uses [ctx_0, self_1, pinger_2, src_3, t_8]
block script.Peer.start_linger halt5 uses [t_8, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_linger rel6 uses [z_9, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_linger rel7 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.start_linger halt8 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_linger go9 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.start_linger chk10 uses [ctx_0, self_1, pinger_2, src_3] facts [isRun(ctx_0)]
block script.Peer.start_linger go11 uses [ctx_0, self_1, pinger_2, src_3, t_8]
block script.Peer.start_linger chk12 uses [ctx_0, self_1, pinger_2, src_3, t_8] facts [isRun(ctx_0)]
block script.Peer.start_linger failed13 uses [t_8]
block script.Peer.start_linger rel14 uses [z_22]
block script.Peer.start_linger go15 uses [ctx_0, self_1, pinger_2, src_3, z_5]
block script.Peer.start_linger chk16 uses [ctx_0, self_1, pinger_2, src_3, z_5] facts [isRun(ctx_0)]
block script.Peer.host.start_linger ok1 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.host.start_linger bad3 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.host.start_linger ok5 uses [ctx_0, self_1, pinger_2, src_3] facts [depthOk(@rt.depth())]
block script.Peer.dive out1 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.dive false2 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.dive ok3 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.dive halt4 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.dive go5 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.dive chk6 uses [ctx_0, self_1, k_2, target_3] facts [isRun(ctx_0)]
block script.Peer.dive stop8 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.dive bad9 uses [ctx_0, self_1, k_2, target_3, t_5]
block script.Peer.dive ok11 uses [ctx_0, self_1, k_2, target_3, t_5] facts [depthOk(@rt.depth())]
block script.Peer.dive true12 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.dive ok13 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.dive halt14 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.dive go15 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.dive chk16 uses [ctx_0, self_1, k_2, target_3] facts [isRun(ctx_0)]
block script.Peer.dive bad17 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.dive ok19 uses [ctx_0, self_1, k_2, target_3] facts [@rt.object_alive(target_3)]
block script.Peer.dive halt20 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.dive go21 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.dive chk22 uses [ctx_0, self_1, k_2, target_3] facts [isRun(ctx_0)]
block script.Peer.host.dive ok1 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.host.dive bad3 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.host.dive ok5 uses [ctx_0, self_1, k_2, target_3] facts [depthOk(@rt.depth())]

script.Peer.init.n(Ctx, script.Peer) -> (int) {
start0(ctx_0: Ctx, self_1: script.Peer):
    case ctx_0 {
        sync(i_6) -> go2()
        run(t_7) -> chk3(t_7)
    }
halt1(z_2: Reason):
    end stop(z_2)
go2():
    end ok(5)
chk3(z_3: &Task):
    plan_4: Empty+Reason = load rt.task_plan(z_3)
    case plan_4 {
        Empty() -> go2()
        Full(r_5) -> halt1(r_5)
    }
}

script.Peer.create(Ctx, script.Peer) -> () {
start0(ctx_0: Ctx, self_1: script.Peer):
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
    ask rt.fail.BindingTerminated(L1_0_5) @L1_0_5 {
        failed(y_5) -> failed3(y_5)
    }
failed3(z_6: Fault):
    end fault(z_6)
ok4():
    old_4: Empty+int = swap member.script.Peer.n(self_1, Full(z_3))
    end ok()
fault5(z_9: Fault):
    end fault(z_9)
bad6():
    ask rt.fail.CallDepth(L1_4_5) @L1_4_5 {
        failed(y_10) -> failed7(y_10)
    }
failed7(z_11: Fault):
    end fault(z_11)
ok8():
    call script.Peer.init.n(ctx_0, self_1) @L1_4_5 {
        ok(y_2) -> ok1(y_2)
        fault(y_8) -> fault5(y_8)
    }
}

script.Peer.poke(Ctx, script.Peer, Object) -> (int) {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object):
    ok_25: bool = check @rt.object_alive(pinger_2)
    case ok_25 {
        false() -> bad14()
        true() -> ok16()
    }
ok1():
    case ctx_0 {
        sync(i_21) -> go12()
        run(t_22) -> chk13(t_22)
    }
halt2(z_3: Reason):
    end stop(z_3)
got3(z_5: int):
    case ctx_0 {
        sync(i_10) -> go5()
        run(t_11) -> chk6(t_11)
    }
halt4(z_6: Reason):
    end stop(z_6)
go5():
    end ok(z_5)
chk6(z_7: &Task):
    plan_8: Empty+Reason = load rt.task_plan(z_7)
    case plan_8 {
        Empty() -> go5()
        Full(r_9) -> halt4(r_9)
    }
bad7():
    ask rt.fail.SlotEmpty(L2_2_3) @L2_2_3 {
        failed(y_12) -> failed8(y_12)
    }
failed8(z_13: Fault):
    end fault(z_13)
bad9():
    ask rt.fail.BindingTerminated(L2_2_3) @L2_2_3 {
        failed(y_15) -> failed10(y_15)
    }
failed10(z_16: Fault):
    end fault(z_16)
ok11():
    t_4: Empty+int = load member.script.Peer.n(self_1)
    case t_4 {
        Empty() -> bad7()
        Full(o_14) -> got3(o_14)
    }
go12():
    ok_17: bool = check @rt.binding_live(self_1)
    case ok_17 {
        false() -> bad9()
        true() -> ok11()
    }
chk13(z_18: &Task):
    plan_19: Empty+Reason = load rt.task_plan(z_18)
    case plan_19 {
        Empty() -> go12()
        Full(r_20) -> halt2(r_20)
    }
bad14():
    ask rt.fail.ObjectFreed(L2_0_1) @L2_0_1 {
        failed(y_23) -> failed15(y_23)
    }
failed15(z_24: Fault):
    end fault(z_24)
ok16():
    ask engine.call.Object.notification(pinger_2, 77, false) @L2_0_1 {
        ok() -> ok1()
    }
}

script.Peer.host.poke(Ctx, script.Peer, Object) -> (int) {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object):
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
    ask rt.fail.CallDepth(L3_0_1) @L3_0_1 {
        failed(y_7) -> failed4(y_7)
    }
failed4(z_8: Fault):
    end fault(z_8)
ok5():
    call script.Peer.poke(ctx_0, self_1, pinger_2) @L3_0_1 {
        ok(y_3) -> ok1(y_3)
        fault(y_5) -> fault2(y_5)
    }
}

script.Peer.ping(Ctx, script.Peer, Object, Object) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object, other_3: Object):
    ok_27: bool = check @rt.object_alive(pinger_2)
    case ok_27 {
        false() -> bad15()
        true() -> ok17()
    }
ok1():
    case ctx_0 {
        sync(i_23) -> go13()
        run(t_24) -> chk14(t_24)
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
    end ok()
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
bad10():
    ask rt.fail.ObjectFreed(L4_2_3) @L4_2_3 {
        failed(y_17) -> failed11(y_17)
    }
failed11(z_18: Fault):
    end fault(z_18)
ok12():
    ask engine.call.Object.notification(other_3, 0, false) @L4_2_3 {
        ok() -> ok3()
    }
go13():
    ok_19: bool = check @rt.object_alive(other_3)
    case ok_19 {
        false() -> bad10()
        true() -> ok12()
    }
chk14(z_20: &Task):
    plan_21: Empty+Reason = load rt.task_plan(z_20)
    case plan_21 {
        Empty() -> go13()
        Full(r_22) -> halt2(r_22)
    }
bad15():
    ask rt.fail.ObjectFreed(L4_0_1) @L4_0_1 {
        failed(y_25) -> failed16(y_25)
    }
failed16(z_26: Fault):
    end fault(z_26)
ok17():
    ask engine.call.Object.notification(pinger_2, 77, false) @L4_0_1 {
        ok() -> ok1()
    }
}

script.Peer.host.ping(Ctx, script.Peer, Object, Object) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object, other_3: Object):
    ok_8: bool = check depthOk(@rt.depth())
    case ok_8 {
        false() -> bad3()
        true() -> ok5()
    }
ok1():
    end ok()
fault2(z_5: Fault):
    end fault(z_5)
bad3():
    ask rt.fail.CallDepth(L5_0_1) @L5_0_1 {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    end fault(z_7)
ok5():
    call script.Peer.ping(ctx_0, self_1, pinger_2, other_3) @L5_0_1 {
        ok() -> ok1()
        fault(y_4) -> fault2(y_4)
    }
}

script.Peer.watch(Ctx, script.Peer, Object, Node) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object, src_3: Node):
    ok_50: bool = check @rt.object_alive(pinger_2)
    case ok_50 {
        false() -> bad26()
        true() -> ok28()
    }
ok1():
    case ctx_0 {
        sync(i_46) -> go24()
        run(t_47) -> chk25(t_47)
    }
halt2(z_4: Reason):
    end stop(z_4)
waiting3(z_7: Ticket[()]):
    case ctx_0 {
        sync(i_36) -> go18()
        run(t_37) -> chk19(t_37)
    }
halt4(z_8: Reason):
    end stop(z_8)
woke5(z_9: ()):
    case ctx_0 {
        sync(i_20) -> go10()
        run(t_21) -> chk11(t_21)
    }
halt6(z_10: Reason):
    end stop(z_10)
halt7(z_11: Reason):
    end stop(z_11)
go8():
    end ok()
chk9(z_12: &Task):
    plan_13: Empty+Reason = load rt.task_plan(z_12)
    case plan_13 {
        Empty() -> go8()
        Full(r_14) -> halt7(r_14)
    }
go10():
    case ctx_0 {
        sync(i_15) -> go8()
        run(t_16) -> chk9(t_16)
    }
chk11(z_17: &Task):
    plan_18: Empty+Reason = load rt.task_plan(z_17)
    case plan_18 {
        Empty() -> go10()
        Full(r_19) -> halt6(r_19)
    }
stopped12(z_22: Reason):
    end stop(z_22)
deep13():
    ask rt.fail.CallDepth(L6_2_4) @L6_2_4 {
        failed(y_23) -> failed14(y_23)
    }
failed14(z_24: Fault):
    end fault(z_24)
halt15(z_27: Reason):
    end stop(z_27)
go16():
    park z_7 {
        resume(v_25) -> woke5(v_25),
        stop(why_26) -> stopped12(why_26),
        deep -> deep13()
    }
chk17(z_28: &Task):
    plan_29: Empty+Reason = load rt.task_plan(z_28)
    case plan_29 {
        Empty() -> go16()
        Full(r_30) -> halt15(r_30)
    }
go18():
    case ctx_0 {
        sync(i_31) -> go16()
        run(t_32) -> chk17(t_32)
    }
chk19(z_33: &Task):
    plan_34: Empty+Reason = load rt.task_plan(z_33)
    case plan_34 {
        Empty() -> go18()
        Full(r_35) -> halt4(r_35)
    }
failed20(z_39: Fault):
    end fault(z_39)
bad21():
    ask rt.fail.SignalSourceGone(L6_2_3) @L6_2_3 {
        failed(y_40) -> failed22(y_40)
    }
failed22(z_41: Fault):
    end fault(z_41)
ok23():
    ask task.wait_signal.Node.ready(t_5) @L6_2_3 {
        waiting(y_6) -> waiting3(y_6)
        failed(y_38) -> failed20(y_38)
    }
go24():
    t_5: Object = pure view(src_3)
    ok_42: bool = check @rt.object_alive(t_5)
    case ok_42 {
        false() -> bad21()
        true() -> ok23()
    }
chk25(z_43: &Task):
    plan_44: Empty+Reason = load rt.task_plan(z_43)
    case plan_44 {
        Empty() -> go24()
        Full(r_45) -> halt2(r_45)
    }
bad26():
    ask rt.fail.ObjectFreed(L6_0_1) @L6_0_1 {
        failed(y_48) -> failed27(y_48)
    }
failed27(z_49: Fault):
    end fault(z_49)
ok28():
    ask engine.call.Object.notification(pinger_2, 77, false) @L6_0_1 {
        ok() -> ok1()
    }
}

script.Peer.start_watch(Ctx, script.Peer, Object, Node) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object, src_3: Node):
    ask task.start.script.Peer.watch(ctx_0, self_1, pinger_2, src_3) @L7_0_3 {
        started(y_4) -> started1(y_4)
        failed(y_28) -> failed17(y_28)
    }
started1(z_5: Task[()]):
    case ctx_0 {
        sync(i_26) -> go15()
        run(t_27) -> chk16(t_27)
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
        sync(i_19) -> go11()
        run(t_20) -> chk12(t_20)
    }
halt5(z_9: Reason):
    ask task.release(t_8) @ℓ {
        done() -> rel6()
    }
rel6():
    end stop(z_9)
rel7():
    case ctx_0 {
        sync(i_14) -> go9()
        run(t_15) -> chk10(t_15)
    }
halt8(z_10: Reason):
    end stop(z_10)
go9():
    end ok()
chk10(z_11: &Task):
    plan_12: Empty+Reason = load rt.task_plan(z_11)
    case plan_12 {
        Empty() -> go9()
        Full(r_13) -> halt8(r_13)
    }
go11():
    ask task.release(t_8) @ℓ {
        done() -> rel7()
    }
chk12(z_16: &Task):
    plan_17: Empty+Reason = load rt.task_plan(z_16)
    case plan_17 {
        Empty() -> go11()
        Full(r_18) -> halt5(r_18)
    }
failed13(z_22: Fault):
    ask task.release(t_8) @ℓ {
        done() -> rel14()
    }
rel14():
    end fault(z_22)
go15():
    t_8: Task = pure view(z_5)
    ask task.detach(t_8, self_1) @L7_0_7 {
        done() -> done4()
        failed(y_21) -> failed13(y_21)
    }
chk16(z_23: &Task):
    plan_24: Empty+Reason = load rt.task_plan(z_23)
    case plan_24 {
        Empty() -> go15()
        Full(r_25) -> halt2(r_25)
    }
failed17(z_29: Fault):
    end fault(z_29)
}

script.Peer.host.start_watch(Ctx, script.Peer, Object, Node) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object, src_3: Node):
    ok_8: bool = check depthOk(@rt.depth())
    case ok_8 {
        false() -> bad3()
        true() -> ok5()
    }
ok1():
    end ok()
fault2(z_5: Fault):
    end fault(z_5)
bad3():
    ask rt.fail.CallDepth(L8_0_1) @L8_0_1 {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    end fault(z_7)
ok5():
    call script.Peer.start_watch(ctx_0, self_1, pinger_2, src_3) @L8_0_1 {
        ok() -> ok1()
        fault(y_4) -> fault2(y_4)
    }
}

script.Peer.child(Ctx, Object) -> () {
start0(ctx_0: Ctx, src_1: Object):
    ok_38: bool = check @rt.object_alive(src_1)
    case ok_38 {
        false() -> bad19()
        true() -> ok21()
    }
waiting1(z_3: Ticket[()]):
    case ctx_0 {
        sync(i_32) -> go16()
        run(t_33) -> chk17(t_33)
    }
halt2(z_4: Reason):
    end stop(z_4)
woke3(z_5: ()):
    case ctx_0 {
        sync(i_16) -> go8()
        run(t_17) -> chk9(t_17)
    }
halt4(z_6: Reason):
    end stop(z_6)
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
    case ctx_0 {
        sync(i_11) -> go6()
        run(t_12) -> chk7(t_12)
    }
chk9(z_13: &Task):
    plan_14: Empty+Reason = load rt.task_plan(z_13)
    case plan_14 {
        Empty() -> go8()
        Full(r_15) -> halt4(r_15)
    }
stopped10(z_18: Reason):
    end stop(z_18)
deep11():
    ask rt.fail.CallDepth(L11_0_2) @L11_0_2 {
        failed(y_19) -> failed12(y_19)
    }
failed12(z_20: Fault):
    end fault(z_20)
halt13(z_23: Reason):
    end stop(z_23)
go14():
    park z_3 {
        resume(v_21) -> woke3(v_21),
        stop(why_22) -> stopped10(why_22),
        deep -> deep11()
    }
chk15(z_24: &Task):
    plan_25: Empty+Reason = load rt.task_plan(z_24)
    case plan_25 {
        Empty() -> go14()
        Full(r_26) -> halt13(r_26)
    }
go16():
    case ctx_0 {
        sync(i_27) -> go14()
        run(t_28) -> chk15(t_28)
    }
chk17(z_29: &Task):
    plan_30: Empty+Reason = load rt.task_plan(z_29)
    case plan_30 {
        Empty() -> go16()
        Full(r_31) -> halt2(r_31)
    }
failed18(z_35: Fault):
    end fault(z_35)
bad19():
    ask rt.fail.SignalSourceGone(L11_0_1) @L11_0_1 {
        failed(y_36) -> failed20(y_36)
    }
failed20(z_37: Fault):
    end fault(z_37)
ok21():
    ask task.wait_signal.Node.ready(src_1) @L11_0_1 {
        waiting(y_2) -> waiting1(y_2)
        failed(y_34) -> failed18(y_34)
    }
}

script.Peer.linger(Ctx, script.Peer, Object, Object) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object, src_3: Object):
    ask task.start.script.Peer.child(ctx_0, src_3) @L12_0_1 {
        started(y_4) -> started1(y_4)
        failed(y_59) -> failed34(y_59)
    }
started1(z_5: Task[()]):
    case ctx_0 {
        sync(i_57) -> go32()
        run(t_58) -> chk33(t_58)
    }
halt2(z_6: Reason):
    end stop(z_6) hand(z_5)
waiting3(z_9: Ticket[()]):
    case ctx_0 {
        sync(i_47) -> go26()
        run(t_48) -> chk27(t_48)
    }
halt4(z_10: Reason):
    end stop(z_10) hand(t_7)
woke5(z_11: ()):
    case ctx_0 {
        sync(i_31) -> go18()
        run(t_32) -> chk19(t_32)
    }
halt6(z_12: Reason):
    end stop(z_12) hand(t_7)
ok7():
    case ctx_0 {
        sync(i_23) -> go13()
        run(t_24) -> chk14(t_24)
    }
halt8(z_13: Reason):
    end stop(z_13) hand(t_7)
rel9():
    case ctx_0 {
        sync(i_18) -> go11()
        run(t_19) -> chk12(t_19)
    }
halt10(z_14: Reason):
    end stop(z_14)
go11():
    end ok()
chk12(z_15: &Task):
    plan_16: Empty+Reason = load rt.task_plan(z_15)
    case plan_16 {
        Empty() -> go11()
        Full(r_17) -> halt10(r_17)
    }
go13():
    ask task.release(t_7) @ℓ {
        done() -> rel9()
    }
chk14(z_20: &Task):
    plan_21: Empty+Reason = load rt.task_plan(z_20)
    case plan_21 {
        Empty() -> go13()
        Full(r_22) -> halt8(r_22)
    }
bad15():
    ask rt.fail.ObjectFreed(L12_2_3) @L12_2_3 {
        failed(y_25) -> failed16(y_25)
    }
failed16(z_26: Fault):
    end fault(z_26) hand(t_7)
ok17():
    ask engine.call.Object.notification(pinger_2, 77, false) @L12_2_3 {
        ok() -> ok7()
    }
go18():
    ok_27: bool = check @rt.object_alive(pinger_2)
    case ok_27 {
        false() -> bad15()
        true() -> ok17()
    }
chk19(z_28: &Task):
    plan_29: Empty+Reason = load rt.task_plan(z_28)
    case plan_29 {
        Empty() -> go18()
        Full(r_30) -> halt6(r_30)
    }
stopped20(z_33: Reason):
    end stop(z_33) hand(t_7)
deep21():
    ask rt.fail.CallDepth(L12_1_3) @L12_1_3 {
        failed(y_34) -> failed22(y_34)
    }
failed22(z_35: Fault):
    end fault(z_35) hand(t_7)
halt23(z_38: Reason):
    end stop(z_38) hand(t_7)
go24():
    park z_9 {
        resume(v_36) -> woke5(v_36),
        stop(why_37) -> stopped20(why_37),
        deep -> deep21()
    }
chk25(z_39: &Task):
    plan_40: Empty+Reason = load rt.task_plan(z_39)
    case plan_40 {
        Empty() -> go24()
        Full(r_41) -> halt23(r_41)
    }
go26():
    case ctx_0 {
        sync(i_42) -> go24()
        run(t_43) -> chk25(t_43)
    }
chk27(z_44: &Task):
    plan_45: Empty+Reason = load rt.task_plan(z_44)
    case plan_45 {
        Empty() -> go26()
        Full(r_46) -> halt4(r_46)
    }
failed28(z_50: Fault):
    end fault(z_50) hand(t_7)
bad29():
    ask rt.fail.SignalSourceGone(L12_1_2) @L12_1_2 {
        failed(y_51) -> failed30(y_51)
    }
failed30(z_52: Fault):
    end fault(z_52) hand(t_7)
ok31():
    ask task.wait_signal.Resource.changed(pinger_2) @L12_1_2 {
        waiting(y_8) -> waiting3(y_8)
        failed(y_49) -> failed28(y_49)
    }
go32():
    t_7: Task = pure view(z_5)
    ok_53: bool = check @rt.object_alive(pinger_2)
    case ok_53 {
        false() -> bad29()
        true() -> ok31()
    }
chk33(z_54: &Task):
    plan_55: Empty+Reason = load rt.task_plan(z_54)
    case plan_55 {
        Empty() -> go32()
        Full(r_56) -> halt2(r_56)
    }
failed34(z_60: Fault):
    end fault(z_60)
}

script.Peer.start_linger(Ctx, script.Peer, Object, Object) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object, src_3: Object):
    ask task.start.script.Peer.linger(ctx_0, self_1, pinger_2, src_3) @L13_0_1 {
        started(y_4) -> started1(y_4)
        failed(y_28) -> failed17(y_28)
    }
started1(z_5: Task[()]):
    case ctx_0 {
        sync(i_26) -> go15()
        run(t_27) -> chk16(t_27)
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
        sync(i_19) -> go11()
        run(t_20) -> chk12(t_20)
    }
halt5(z_9: Reason):
    ask task.release(t_8) @ℓ {
        done() -> rel6()
    }
rel6():
    end stop(z_9)
rel7():
    case ctx_0 {
        sync(i_14) -> go9()
        run(t_15) -> chk10(t_15)
    }
halt8(z_10: Reason):
    end stop(z_10)
go9():
    end ok()
chk10(z_11: &Task):
    plan_12: Empty+Reason = load rt.task_plan(z_11)
    case plan_12 {
        Empty() -> go9()
        Full(r_13) -> halt8(r_13)
    }
go11():
    ask task.release(t_8) @ℓ {
        done() -> rel7()
    }
chk12(z_16: &Task):
    plan_17: Empty+Reason = load rt.task_plan(z_16)
    case plan_17 {
        Empty() -> go11()
        Full(r_18) -> halt5(r_18)
    }
failed13(z_22: Fault):
    ask task.release(t_8) @ℓ {
        done() -> rel14()
    }
rel14():
    end fault(z_22)
go15():
    t_8: Task = pure view(z_5)
    ask task.detach(t_8, self_1) @L13_0_2 {
        done() -> done4()
        failed(y_21) -> failed13(y_21)
    }
chk16(z_23: &Task):
    plan_24: Empty+Reason = load rt.task_plan(z_23)
    case plan_24 {
        Empty() -> go15()
        Full(r_25) -> halt2(r_25)
    }
failed17(z_29: Fault):
    end fault(z_29)
}

script.Peer.host.start_linger(Ctx, script.Peer, Object, Object) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object, src_3: Object):
    ok_8: bool = check depthOk(@rt.depth())
    case ok_8 {
        false() -> bad3()
        true() -> ok5()
    }
ok1():
    end ok()
fault2(z_5: Fault):
    end fault(z_5)
bad3():
    ask rt.fail.CallDepth(L14_0_1) @L14_0_1 {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    end fault(z_7)
ok5():
    call script.Peer.start_linger(ctx_0, self_1, pinger_2, src_3) @L14_0_1 {
        ok() -> ok1()
        fault(y_4) -> fault2(y_4)
    }
}

script.Peer.dive(Ctx, script.Peer, int, Object) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, k_2: int, target_3: Object):
    t_4: bool = pure eqInt(k_2, 0)
    case t_4 {
        false() -> false2()
        true() -> true12()
    }
out1():
    case ctx_0 {
        sync(i_32) -> go21()
        run(t_33) -> chk22(t_33)
    }
false2():
    t_5: int = pure subInt(k_2, 1)
    ok_18: bool = check depthOk(@rt.depth())
    case ok_18 {
        false() -> bad9()
        true() -> ok11()
    }
ok3():
    case ctx_0 {
        sync(i_10) -> go5()
        run(t_11) -> chk6(t_11)
    }
halt4(z_6: Reason):
    end stop(z_6)
go5():
    jump out1()
chk6(z_7: &Task):
    plan_8: Empty+Reason = load rt.task_plan(z_7)
    case plan_8 {
        Empty() -> go5()
        Full(r_9) -> halt4(r_9)
    }
fault7(z_13: Fault):
    end fault(z_13)
stop8(z_15: Reason):
    end stop(z_15)
bad9():
    ask rt.fail.CallDepth(L9_2_4) @L9_2_4 {
        failed(y_16) -> failed10(y_16)
    }
failed10(z_17: Fault):
    end fault(z_17)
ok11():
    call script.Peer.dive(ctx_0, self_1, t_5, target_3) @L9_2_4 {
        ok() -> ok3()
        fault(y_12) -> fault7(y_12)
        stop(y_14) -> stop8(y_14)
    }
true12():
    ok_27: bool = check @rt.object_alive(target_3)
    case ok_27 {
        false() -> bad17()
        true() -> ok19()
    }
ok13():
    case ctx_0 {
        sync(i_23) -> go15()
        run(t_24) -> chk16(t_24)
    }
halt14(z_19: Reason):
    end stop(z_19)
go15():
    jump out1()
chk16(z_20: &Task):
    plan_21: Empty+Reason = load rt.task_plan(z_20)
    case plan_21 {
        Empty() -> go15()
        Full(r_22) -> halt14(r_22)
    }
bad17():
    ask rt.fail.ObjectFreed(L9_1_2) @L9_1_2 {
        failed(y_25) -> failed18(y_25)
    }
failed18(z_26: Fault):
    end fault(z_26)
ok19():
    ask engine.call.Object.notification(target_3, 13, false) @L9_1_2 {
        ok() -> ok13()
    }
halt20(z_28: Reason):
    end stop(z_28)
go21():
    end ok()
chk22(z_29: &Task):
    plan_30: Empty+Reason = load rt.task_plan(z_29)
    case plan_30 {
        Empty() -> go21()
        Full(r_31) -> halt20(r_31)
    }
}

script.Peer.host.dive(Ctx, script.Peer, int, Object) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, k_2: int, target_3: Object):
    ok_8: bool = check depthOk(@rt.depth())
    case ok_8 {
        false() -> bad3()
        true() -> ok5()
    }
ok1():
    end ok()
fault2(z_5: Fault):
    end fault(z_5)
bad3():
    ask rt.fail.CallDepth(L10_0_1) @L10_0_1 {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    end fault(z_7)
ok5():
    call script.Peer.dive(ctx_0, self_1, k_2, target_3) @L10_0_1 {
        ok() -> ok1()
        fault(y_4) -> fault2(y_4)
    }
}
