type Object = class
type Node = class extends Object
type script.Peer = class extends Node bound
type Task[R] = class
storage member.script.Peer.n(script.Peer): int shared pre @rt.binding_live.script.Peer(#0) else BindingTerminated empty SlotEmpty
storage member.script.Peer.pinger(script.Peer): Object shared pre @rt.binding_live.script.Peer(#0) else BindingTerminated empty SlotEmpty
storage member.script.Peer.src(script.Peer): Node shared pre @rt.binding_live.script.Peer(#0) else BindingTerminated empty SlotEmpty
storage member.script.Peer.mate(script.Peer): script.Peer shared pre @rt.binding_live.script.Peer(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Peer(script.Peer): bool ro shared empty BindingTerminated
storage rt.object_alive(Object): bool ro shared
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request rt.fail.SignalSourceGone(Site) fails SignalSourceGone { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request task.start.script.Peer.watch(Ctx, script.Peer) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.start.script.Peer.child(Ctx, script.Peer) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.start.script.Peer.linger(Ctx, script.Peer) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.detach(Task, script.Peer) borrow [0, 1] { done() failed(Fault) fault }
request task.release(Task) take [0] yields releases { done() }
request task.wait_signal.Node.ready(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request task.wait_signal.Resource.changed(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request engine.call.Object.notification(Object, int, bool) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Peer.var.n(Ctx, script.Peer) -> (int) delta 1 { ok fault stop }
contract script.Peer.class.new(Ctx, script.Peer) -> () ctx sync final { ok fault }
contract script.Peer.poke(Ctx, script.Peer, Object) -> (int) delta 1 { ok fault stop }
contract script.Peer.extends.poke(Ctx, script.Peer, Object) -> (int) ctx sync final { ok fault }
contract script.Peer.ping(Ctx, script.Peer, Object, Object) -> () delta 1 { ok fault stop }
contract script.Peer.extends.ping(Ctx, script.Peer, Object, Object) -> () ctx sync final { ok fault }
contract script.Peer.watch(Ctx, script.Peer) -> () ctx run final { ok fault stop }
contract script.Peer.start_watch(Ctx, script.Peer, Object, Node) -> () delta 1 { ok fault stop }
contract script.Peer.extends.start_watch(Ctx, script.Peer, Object, Node) -> () ctx sync final { ok fault }
contract script.Peer.child(Ctx, script.Peer) -> () ctx run final { ok fault stop }
contract script.Peer.linger(Ctx, script.Peer) -> () ctx run final { ok fault stop }
contract script.Peer.start_linger(Ctx, script.Peer, Object, script.Peer) -> () delta 1 { ok fault stop }
contract script.Peer.extends.start_linger(Ctx, script.Peer, Object, script.Peer) -> () ctx sync final { ok fault }
contract script.Peer.dive(Ctx, script.Peer, int, Object) -> () delta 1 { ok fault stop }
contract script.Peer.extends.dive(Ctx, script.Peer, int, Object) -> () ctx sync final { ok fault }
block script.Peer.var.n halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.var.n go2 uses [ctx_0, self_1]
block script.Peer.var.n chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Peer.class.new ok1 uses [ctx_0, self_1]
block script.Peer.class.new bad2 uses [ctx_0, self_1, z_3]
block script.Peer.class.new ok4 uses [ctx_0, self_1, z_3] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.class.new bad6 uses [ctx_0, self_1]
block script.Peer.class.new ok8 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Peer.poke ok1 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.poke got3 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke halt4 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.poke go5 uses [ctx_0, self_1, pinger_2, z_5]
block script.Peer.poke chk6 uses [ctx_0, self_1, pinger_2, z_5] facts [isRun(ctx_0)]
block script.Peer.poke bad7 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke bad9 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke ok11 uses [ctx_0, self_1, pinger_2] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.poke go12 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke chk13 uses [ctx_0, self_1, pinger_2] facts [isRun(ctx_0)]
block script.Peer.poke bad14 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke ok16 uses [ctx_0, self_1, pinger_2] facts [@rt.object_alive(pinger_2)]
block script.Peer.extends.poke ok1 uses [ctx_0, self_1, pinger_2]
block script.Peer.extends.poke bad3 uses [ctx_0, self_1, pinger_2]
block script.Peer.extends.poke ok5 uses [ctx_0, self_1, pinger_2] facts [depthOk(@rt.depth())]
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
block script.Peer.extends.ping ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.extends.ping bad3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.extends.ping ok5 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Peer.watch got1 uses [ctx_0, self_1]
block script.Peer.watch ok2 uses [ctx_0, self_1]
block script.Peer.watch halt3 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.watch got4 uses [ctx_0, self_1]
block script.Peer.watch waiting5 uses [ctx_0, self_1]
block script.Peer.watch halt6 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.watch woke7 uses [ctx_0, self_1]
block script.Peer.watch halt8 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.watch halt9 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.watch go10 uses [ctx_0, self_1]
block script.Peer.watch chk11 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Peer.watch go12 uses [ctx_0, self_1, z_11]
block script.Peer.watch chk13 uses [ctx_0, self_1, z_11] facts [isRun(ctx_0)]
block script.Peer.watch deep15 uses [ctx_0, self_1, z_9]
block script.Peer.watch halt17 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.watch go18 uses [ctx_0, self_1, z_9]
block script.Peer.watch chk19 uses [ctx_0, self_1, z_9] facts [isRun(ctx_0)]
block script.Peer.watch go20 uses [ctx_0, self_1, z_9]
block script.Peer.watch chk21 uses [ctx_0, self_1, z_9] facts [isRun(ctx_0)]
block script.Peer.watch bad23 uses [ctx_0, self_1, t_7]
block script.Peer.watch ok25 uses [ctx_0, self_1, t_7] facts [@rt.object_alive(t_7)]
block script.Peer.watch bad26 uses [ctx_0, self_1]
block script.Peer.watch bad28 uses [ctx_0, self_1]
block script.Peer.watch ok30 uses [ctx_0, self_1] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.watch go31 uses [ctx_0, self_1]
block script.Peer.watch chk32 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Peer.watch bad33 uses [ctx_0, self_1, z_3]
block script.Peer.watch ok35 uses [ctx_0, self_1, z_3] facts [@rt.object_alive(z_3)]
block script.Peer.watch bad36 uses [ctx_0, self_1]
block script.Peer.watch bad38 uses [ctx_0, self_1]
block script.Peer.watch ok40 uses [ctx_0, self_1] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.start_watch started1 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.start_watch halt2 uses [z_7, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_watch rel3 uses [z_8, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_watch done4 uses [ctx_0, self_1, pinger_2, src_3, t_10]
block script.Peer.start_watch halt5 uses [t_10, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_watch rel6 uses [z_11, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_watch rel7 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.start_watch halt8 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_watch go9 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.start_watch chk10 uses [ctx_0, self_1, pinger_2, src_3] facts [isRun(ctx_0)]
block script.Peer.start_watch go11 uses [ctx_0, self_1, pinger_2, src_3, t_10]
block script.Peer.start_watch chk12 uses [ctx_0, self_1, pinger_2, src_3, t_10] facts [isRun(ctx_0)]
block script.Peer.start_watch failed13 uses [t_10]
block script.Peer.start_watch rel14 uses [z_24]
block script.Peer.start_watch go15 uses [ctx_0, self_1, pinger_2, src_3, z_7]
block script.Peer.start_watch chk16 uses [ctx_0, self_1, pinger_2, src_3, z_7] facts [isRun(ctx_0)]
block script.Peer.start_watch bad18 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.start_watch ok20 uses [ctx_0, self_1, pinger_2, src_3] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.start_watch bad21 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.start_watch ok23 uses [ctx_0, self_1, pinger_2, src_3] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.extends.start_watch ok1 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.extends.start_watch bad3 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.extends.start_watch ok5 uses [ctx_0, self_1, pinger_2, src_3] facts [depthOk(@rt.depth())]
block script.Peer.child waiting1 uses [ctx_0, self_1]
block script.Peer.child halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.child woke3 uses [ctx_0, self_1]
block script.Peer.child halt4 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.child halt5 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.child go6 uses [ctx_0, self_1]
block script.Peer.child chk7 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Peer.child go8 uses [ctx_0, self_1, z_6]
block script.Peer.child chk9 uses [ctx_0, self_1, z_6] facts [isRun(ctx_0)]
block script.Peer.child deep11 uses [ctx_0, self_1, z_4]
block script.Peer.child halt13 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.child go14 uses [ctx_0, self_1, z_4]
block script.Peer.child chk15 uses [ctx_0, self_1, z_4] facts [isRun(ctx_0)]
block script.Peer.child go16 uses [ctx_0, self_1, z_4]
block script.Peer.child chk17 uses [ctx_0, self_1, z_4] facts [isRun(ctx_0)]
block script.Peer.child bad19 uses [ctx_0, self_1, t_2]
block script.Peer.child ok21 uses [ctx_0, self_1, t_2] facts [@rt.object_alive(t_2)]
block script.Peer.linger got1 uses [ctx_0, self_1]
block script.Peer.linger started2 uses [ctx_0, self_1]
block script.Peer.linger halt3 uses [z_5, ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger got4 uses [ctx_0, self_1, t_7]
block script.Peer.linger waiting5 uses [ctx_0, self_1, t_7]
block script.Peer.linger halt6 uses [t_7, ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger woke7 uses [ctx_0, self_1, t_7]
block script.Peer.linger halt8 uses [t_7, ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger got9 uses [ctx_0, self_1, t_7]
block script.Peer.linger ok10 uses [ctx_0, self_1, t_7]
block script.Peer.linger halt11 uses [t_7, ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger rel12 uses [ctx_0, self_1]
block script.Peer.linger halt13 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger go14 uses [ctx_0, self_1]
block script.Peer.linger chk15 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Peer.linger go16 uses [ctx_0, self_1, t_7]
block script.Peer.linger chk17 uses [ctx_0, self_1, t_7] facts [isRun(ctx_0)]
block script.Peer.linger bad18 uses [ctx_0, self_1, t_7, z_16]
block script.Peer.linger failed19 uses [t_7]
block script.Peer.linger ok20 uses [ctx_0, self_1, t_7, z_16] facts [@rt.object_alive(z_16)]
block script.Peer.linger bad21 uses [ctx_0, self_1, t_7]
block script.Peer.linger failed22 uses [t_7]
block script.Peer.linger bad23 uses [ctx_0, self_1, t_7]
block script.Peer.linger failed24 uses [t_7]
block script.Peer.linger ok25 uses [ctx_0, self_1, t_7] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.linger go26 uses [ctx_0, self_1, t_7, z_13]
block script.Peer.linger chk27 uses [ctx_0, self_1, t_7, z_13] facts [isRun(ctx_0)]
block script.Peer.linger stopped28 uses [t_7]
block script.Peer.linger deep29 uses [ctx_0, self_1, t_7, z_11]
block script.Peer.linger failed30 uses [t_7]
block script.Peer.linger halt31 uses [t_7, ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger go32 uses [ctx_0, self_1, t_7, z_11]
block script.Peer.linger chk33 uses [ctx_0, self_1, t_7, z_11] facts [isRun(ctx_0)]
block script.Peer.linger go34 uses [ctx_0, self_1, t_7, z_11]
block script.Peer.linger chk35 uses [ctx_0, self_1, t_7, z_11] facts [isRun(ctx_0)]
block script.Peer.linger failed36 uses [t_7]
block script.Peer.linger bad37 uses [ctx_0, self_1, t_7, z_9]
block script.Peer.linger failed38 uses [t_7]
block script.Peer.linger ok39 uses [ctx_0, self_1, t_7, z_9] facts [@rt.object_alive(z_9)]
block script.Peer.linger bad40 uses [ctx_0, self_1, t_7]
block script.Peer.linger failed41 uses [t_7]
block script.Peer.linger bad42 uses [ctx_0, self_1, t_7]
block script.Peer.linger failed43 uses [t_7]
block script.Peer.linger ok44 uses [ctx_0, self_1, t_7] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.linger go45 uses [ctx_0, self_1, z_5]
block script.Peer.linger chk46 uses [ctx_0, self_1, z_5] facts [isRun(ctx_0)]
block script.Peer.linger bad48 uses [ctx_0, self_1]
block script.Peer.linger bad50 uses [ctx_0, self_1]
block script.Peer.linger ok52 uses [ctx_0, self_1] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.start_linger started1 uses [ctx_0, self_1, pinger_2, mate_3]
block script.Peer.start_linger halt2 uses [z_7, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_linger rel3 uses [z_8, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_linger done4 uses [ctx_0, self_1, pinger_2, mate_3, t_10]
block script.Peer.start_linger halt5 uses [t_10, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_linger rel6 uses [z_11, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_linger rel7 uses [ctx_0, self_1, pinger_2, mate_3]
block script.Peer.start_linger halt8 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_linger go9 uses [ctx_0, self_1, pinger_2, mate_3]
block script.Peer.start_linger chk10 uses [ctx_0, self_1, pinger_2, mate_3] facts [isRun(ctx_0)]
block script.Peer.start_linger go11 uses [ctx_0, self_1, pinger_2, mate_3, t_10]
block script.Peer.start_linger chk12 uses [ctx_0, self_1, pinger_2, mate_3, t_10] facts [isRun(ctx_0)]
block script.Peer.start_linger failed13 uses [t_10]
block script.Peer.start_linger rel14 uses [z_24]
block script.Peer.start_linger go15 uses [ctx_0, self_1, pinger_2, mate_3, z_7]
block script.Peer.start_linger chk16 uses [ctx_0, self_1, pinger_2, mate_3, z_7] facts [isRun(ctx_0)]
block script.Peer.start_linger bad18 uses [ctx_0, self_1, pinger_2, mate_3]
block script.Peer.start_linger ok20 uses [ctx_0, self_1, pinger_2, mate_3] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.start_linger bad21 uses [ctx_0, self_1, pinger_2, mate_3]
block script.Peer.start_linger ok23 uses [ctx_0, self_1, pinger_2, mate_3] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.extends.start_linger ok1 uses [ctx_0, self_1, pinger_2, mate_3]
block script.Peer.extends.start_linger bad3 uses [ctx_0, self_1, pinger_2, mate_3]
block script.Peer.extends.start_linger ok5 uses [ctx_0, self_1, pinger_2, mate_3] facts [depthOk(@rt.depth())]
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
block script.Peer.extends.dive ok1 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.extends.dive bad3 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.extends.dive ok5 uses [ctx_0, self_1, k_2, target_3] facts [depthOk(@rt.depth())]

script.Peer.var.n(Ctx, script.Peer) -> (int) {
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

script.Peer.class.new(Ctx, script.Peer) -> () {
start0(ctx_0: Ctx, self_1: script.Peer):
    ok_12: bool = check depthOk(@rt.depth())
    case ok_12 {
        false() -> bad6()
        true() -> ok8()
    }
ok1(z_3: int):
    ok_7: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_7 {
        false() -> bad2()
        true() -> ok4()
    }
bad2():
    ask rt.fail.BindingTerminated(class#decl_2) @class#decl_2 {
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
    ask rt.fail.CallDepth(class#decl_1) @class#decl_1 {
        failed(y_10) -> failed7(y_10)
    }
failed7(z_11: Fault):
    end fault(z_11)
ok8():
    call script.Peer.var.n(ctx_0, self_1) @class#decl_1 {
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
    ask rt.fail.SlotEmpty(poke#func_2) @poke#func_2 {
        failed(y_12) -> failed8(y_12)
    }
failed8(z_13: Fault):
    end fault(z_13)
bad9():
    ask rt.fail.BindingTerminated(poke#func_2) @poke#func_2 {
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
    ok_17: bool = check @rt.binding_live.script.Peer(self_1)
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
    ask rt.fail.ObjectFreed(poke#func_1) @poke#func_1 {
        failed(y_23) -> failed15(y_23)
    }
failed15(z_24: Fault):
    end fault(z_24)
ok16():
    ask engine.call.Object.notification(pinger_2, 77, false) @poke#func_1 {
        ok() -> ok1()
    }
}

script.Peer.extends.poke(Ctx, script.Peer, Object) -> (int) {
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
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_7) -> failed4(y_7)
    }
failed4(z_8: Fault):
    end fault(z_8)
ok5():
    call script.Peer.poke(ctx_0, self_1, pinger_2) @ℓ {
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
    ask rt.fail.ObjectFreed(ping#func_2) @ping#func_2 {
        failed(y_17) -> failed11(y_17)
    }
failed11(z_18: Fault):
    end fault(z_18)
ok12():
    ask engine.call.Object.notification(other_3, 0, false) @ping#func_2 {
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
    ask rt.fail.ObjectFreed(ping#func_1) @ping#func_1 {
        failed(y_25) -> failed16(y_25)
    }
failed16(z_26: Fault):
    end fault(z_26)
ok17():
    ask engine.call.Object.notification(pinger_2, 77, false) @ping#func_1 {
        ok() -> ok1()
    }
}

script.Peer.extends.ping(Ctx, script.Peer, Object, Object) -> () {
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
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    end fault(z_7)
ok5():
    call script.Peer.ping(ctx_0, self_1, pinger_2, other_3) @ℓ {
        ok() -> ok1()
        fault(y_4) -> fault2(y_4)
    }
}

script.Peer.watch(Ctx, script.Peer) -> () {
start0(ctx_0: Ctx, self_1: script.Peer):
    ok_64: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_64 {
        false() -> bad38()
        true() -> ok40()
    }
got1(z_3: Object):
    ok_58: bool = check @rt.object_alive(z_3)
    case ok_58 {
        false() -> bad33()
        true() -> ok35()
    }
ok2():
    case ctx_0 {
        sync(i_54) -> go31()
        run(t_55) -> chk32(t_55)
    }
halt3(z_4: Reason):
    end stop(z_4)
got4(z_6: Node):
    t_7: Object = pure view(z_6)
    ok_44: bool = check @rt.object_alive(t_7)
    case ok_44 {
        false() -> bad23()
        true() -> ok25()
    }
waiting5(z_9: Ticket[()]):
    case ctx_0 {
        sync(i_38) -> go20()
        run(t_39) -> chk21(t_39)
    }
halt6(z_10: Reason):
    end stop(z_10)
woke7(z_11: ()):
    case ctx_0 {
        sync(i_22) -> go12()
        run(t_23) -> chk13(t_23)
    }
halt8(z_12: Reason):
    end stop(z_12)
halt9(z_13: Reason):
    end stop(z_13)
go10():
    end ok()
chk11(z_14: &Task):
    plan_15: Empty+Reason = load rt.task_plan(z_14)
    case plan_15 {
        Empty() -> go10()
        Full(r_16) -> halt9(r_16)
    }
go12():
    case ctx_0 {
        sync(i_17) -> go10()
        run(t_18) -> chk11(t_18)
    }
chk13(z_19: &Task):
    plan_20: Empty+Reason = load rt.task_plan(z_19)
    case plan_20 {
        Empty() -> go12()
        Full(r_21) -> halt8(r_21)
    }
stopped14(z_24: Reason):
    end stop(z_24)
deep15():
    ask rt.fail.CallDepth(watch#func_6) @watch#func_6 {
        failed(y_25) -> failed16(y_25)
    }
failed16(z_26: Fault):
    end fault(z_26)
halt17(z_29: Reason):
    end stop(z_29)
go18():
    park z_9 {
        resume(v_27) -> woke7(v_27),
        stop(why_28) -> stopped14(why_28),
        deep -> deep15()
    }
chk19(z_30: &Task):
    plan_31: Empty+Reason = load rt.task_plan(z_30)
    case plan_31 {
        Empty() -> go18()
        Full(r_32) -> halt17(r_32)
    }
go20():
    case ctx_0 {
        sync(i_33) -> go18()
        run(t_34) -> chk19(t_34)
    }
chk21(z_35: &Task):
    plan_36: Empty+Reason = load rt.task_plan(z_35)
    case plan_36 {
        Empty() -> go20()
        Full(r_37) -> halt6(r_37)
    }
failed22(z_41: Fault):
    end fault(z_41)
bad23():
    ask rt.fail.SignalSourceGone(watch#func_5) @watch#func_5 {
        failed(y_42) -> failed24(y_42)
    }
failed24(z_43: Fault):
    end fault(z_43)
ok25():
    ask task.wait_signal.Node.ready(t_7) @watch#func_5 {
        waiting(y_8) -> waiting5(y_8)
        failed(y_40) -> failed22(y_40)
    }
bad26():
    ask rt.fail.SlotEmpty(watch#func_3) @watch#func_3 {
        failed(y_45) -> failed27(y_45)
    }
failed27(z_46: Fault):
    end fault(z_46)
bad28():
    ask rt.fail.BindingTerminated(watch#func_3) @watch#func_3 {
        failed(y_48) -> failed29(y_48)
    }
failed29(z_49: Fault):
    end fault(z_49)
ok30():
    t_5: Empty+Node = load member.script.Peer.src(self_1)
    case t_5 {
        Empty() -> bad26()
        Full(o_47) -> got4(o_47)
    }
go31():
    ok_50: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_50 {
        false() -> bad28()
        true() -> ok30()
    }
chk32(z_51: &Task):
    plan_52: Empty+Reason = load rt.task_plan(z_51)
    case plan_52 {
        Empty() -> go31()
        Full(r_53) -> halt3(r_53)
    }
bad33():
    ask rt.fail.ObjectFreed(watch#func_2) @watch#func_2 {
        failed(y_56) -> failed34(y_56)
    }
failed34(z_57: Fault):
    end fault(z_57)
ok35():
    ask engine.call.Object.notification(z_3, 77, false) @watch#func_2 {
        ok() -> ok2()
    }
bad36():
    ask rt.fail.SlotEmpty(watch#func_1) @watch#func_1 {
        failed(y_59) -> failed37(y_59)
    }
failed37(z_60: Fault):
    end fault(z_60)
bad38():
    ask rt.fail.BindingTerminated(watch#func_1) @watch#func_1 {
        failed(y_62) -> failed39(y_62)
    }
failed39(z_63: Fault):
    end fault(z_63)
ok40():
    t_2: Empty+Object = load member.script.Peer.pinger(self_1)
    case t_2 {
        Empty() -> bad36()
        Full(o_61) -> got1(o_61)
    }
}

script.Peer.start_watch(Ctx, script.Peer, Object, Node) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object, src_3: Node):
    ok_37: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_37 {
        false() -> bad21()
        true() -> ok23()
    }
started1(z_7: Task[()]):
    case ctx_0 {
        sync(i_28) -> go15()
        run(t_29) -> chk16(t_29)
    }
halt2(z_8: Reason):
    o_9: Task = pure view(z_7)
    ask task.release(o_9) @ℓ {
        done() -> rel3()
    }
rel3():
    end stop(z_8)
done4():
    case ctx_0 {
        sync(i_21) -> go11()
        run(t_22) -> chk12(t_22)
    }
halt5(z_11: Reason):
    ask task.release(t_10) @ℓ {
        done() -> rel6()
    }
rel6():
    end stop(z_11)
rel7():
    case ctx_0 {
        sync(i_16) -> go9()
        run(t_17) -> chk10(t_17)
    }
halt8(z_12: Reason):
    end stop(z_12)
go9():
    end ok()
chk10(z_13: &Task):
    plan_14: Empty+Reason = load rt.task_plan(z_13)
    case plan_14 {
        Empty() -> go9()
        Full(r_15) -> halt8(r_15)
    }
go11():
    ask task.release(t_10) @ℓ {
        done() -> rel7()
    }
chk12(z_18: &Task):
    plan_19: Empty+Reason = load rt.task_plan(z_18)
    case plan_19 {
        Empty() -> go11()
        Full(r_20) -> halt5(r_20)
    }
failed13(z_24: Fault):
    ask task.release(t_10) @ℓ {
        done() -> rel14()
    }
rel14():
    end fault(z_24)
go15():
    t_10: Task = pure view(z_7)
    ask task.detach(t_10, self_1) @start_watch#func_5 {
        done() -> done4()
        failed(y_23) -> failed13(y_23)
    }
chk16(z_25: &Task):
    plan_26: Empty+Reason = load rt.task_plan(z_25)
    case plan_26 {
        Empty() -> go15()
        Full(r_27) -> halt2(r_27)
    }
failed17(z_31: Fault):
    end fault(z_31)
bad18():
    ask rt.fail.BindingTerminated(start_watch#func_2) @start_watch#func_2 {
        failed(y_32) -> failed19(y_32)
    }
failed19(z_33: Fault):
    end fault(z_33)
ok20():
    old_5: Empty+Node = swap member.script.Peer.src(self_1, Full(src_3))
    ask task.start.script.Peer.watch(ctx_0, self_1) @start_watch#func_3 {
        started(y_6) -> started1(y_6)
        failed(y_30) -> failed17(y_30)
    }
bad21():
    ask rt.fail.BindingTerminated(start_watch#func_1) @start_watch#func_1 {
        failed(y_35) -> failed22(y_35)
    }
failed22(z_36: Fault):
    end fault(z_36)
ok23():
    old_4: Empty+Object = swap member.script.Peer.pinger(self_1, Full(pinger_2))
    ok_34: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_34 {
        false() -> bad18()
        true() -> ok20()
    }
}

script.Peer.extends.start_watch(Ctx, script.Peer, Object, Node) -> () {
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
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    end fault(z_7)
ok5():
    call script.Peer.start_watch(ctx_0, self_1, pinger_2, src_3) @ℓ {
        ok() -> ok1()
        fault(y_4) -> fault2(y_4)
    }
}

script.Peer.child(Ctx, script.Peer) -> () {
start0(ctx_0: Ctx, self_1: script.Peer):
    t_2: Object = pure view(self_1)
    ok_39: bool = check @rt.object_alive(t_2)
    case ok_39 {
        false() -> bad19()
        true() -> ok21()
    }
waiting1(z_4: Ticket[()]):
    case ctx_0 {
        sync(i_33) -> go16()
        run(t_34) -> chk17(t_34)
    }
halt2(z_5: Reason):
    end stop(z_5)
woke3(z_6: ()):
    case ctx_0 {
        sync(i_17) -> go8()
        run(t_18) -> chk9(t_18)
    }
halt4(z_7: Reason):
    end stop(z_7)
halt5(z_8: Reason):
    end stop(z_8)
go6():
    end ok()
chk7(z_9: &Task):
    plan_10: Empty+Reason = load rt.task_plan(z_9)
    case plan_10 {
        Empty() -> go6()
        Full(r_11) -> halt5(r_11)
    }
go8():
    case ctx_0 {
        sync(i_12) -> go6()
        run(t_13) -> chk7(t_13)
    }
chk9(z_14: &Task):
    plan_15: Empty+Reason = load rt.task_plan(z_14)
    case plan_15 {
        Empty() -> go8()
        Full(r_16) -> halt4(r_16)
    }
stopped10(z_19: Reason):
    end stop(z_19)
deep11():
    ask rt.fail.CallDepth(child#func_3) @child#func_3 {
        failed(y_20) -> failed12(y_20)
    }
failed12(z_21: Fault):
    end fault(z_21)
halt13(z_24: Reason):
    end stop(z_24)
go14():
    park z_4 {
        resume(v_22) -> woke3(v_22),
        stop(why_23) -> stopped10(why_23),
        deep -> deep11()
    }
chk15(z_25: &Task):
    plan_26: Empty+Reason = load rt.task_plan(z_25)
    case plan_26 {
        Empty() -> go14()
        Full(r_27) -> halt13(r_27)
    }
go16():
    case ctx_0 {
        sync(i_28) -> go14()
        run(t_29) -> chk15(t_29)
    }
chk17(z_30: &Task):
    plan_31: Empty+Reason = load rt.task_plan(z_30)
    case plan_31 {
        Empty() -> go16()
        Full(r_32) -> halt2(r_32)
    }
failed18(z_36: Fault):
    end fault(z_36)
bad19():
    ask rt.fail.SignalSourceGone(child#func_2) @child#func_2 {
        failed(y_37) -> failed20(y_37)
    }
failed20(z_38: Fault):
    end fault(z_38)
ok21():
    ask task.wait_signal.Node.ready(t_2) @child#func_2 {
        waiting(y_3) -> waiting1(y_3)
        failed(y_35) -> failed18(y_35)
    }
}

script.Peer.linger(Ctx, script.Peer) -> () {
start0(ctx_0: Ctx, self_1: script.Peer):
    ok_82: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_82 {
        false() -> bad50()
        true() -> ok52()
    }
got1(z_3: script.Peer):
    ask task.start.script.Peer.child(ctx_0, z_3) @linger#func_2 {
        started(y_4) -> started2(y_4)
        failed(y_75) -> failed47(y_75)
    }
started2(z_5: Task[()]):
    case ctx_0 {
        sync(i_73) -> go45()
        run(t_74) -> chk46(t_74)
    }
halt3(z_6: Reason):
    end stop(z_6) hand(z_5)
got4(z_9: Object):
    ok_63: bool = check @rt.object_alive(z_9)
    case ok_63 {
        false() -> bad37()
        true() -> ok39()
    }
waiting5(z_11: Ticket[()]):
    case ctx_0 {
        sync(i_57) -> go34()
        run(t_58) -> chk35(t_58)
    }
halt6(z_12: Reason):
    end stop(z_12) hand(t_7)
woke7(z_13: ()):
    case ctx_0 {
        sync(i_41) -> go26()
        run(t_42) -> chk27(t_42)
    }
halt8(z_14: Reason):
    end stop(z_14) hand(t_7)
got9(z_16: Object):
    ok_31: bool = check @rt.object_alive(z_16)
    case ok_31 {
        false() -> bad18()
        true() -> ok20()
    }
ok10():
    case ctx_0 {
        sync(i_27) -> go16()
        run(t_28) -> chk17(t_28)
    }
halt11(z_17: Reason):
    end stop(z_17) hand(t_7)
rel12():
    case ctx_0 {
        sync(i_22) -> go14()
        run(t_23) -> chk15(t_23)
    }
halt13(z_18: Reason):
    end stop(z_18)
go14():
    end ok()
chk15(z_19: &Task):
    plan_20: Empty+Reason = load rt.task_plan(z_19)
    case plan_20 {
        Empty() -> go14()
        Full(r_21) -> halt13(r_21)
    }
go16():
    ask task.release(t_7) @ℓ {
        done() -> rel12()
    }
chk17(z_24: &Task):
    plan_25: Empty+Reason = load rt.task_plan(z_24)
    case plan_25 {
        Empty() -> go16()
        Full(r_26) -> halt11(r_26)
    }
bad18():
    ask rt.fail.ObjectFreed(linger#func_8) @linger#func_8 {
        failed(y_29) -> failed19(y_29)
    }
failed19(z_30: Fault):
    end fault(z_30) hand(t_7)
ok20():
    ask engine.call.Object.notification(z_16, 77, false) @linger#func_8 {
        ok() -> ok10()
    }
bad21():
    ask rt.fail.SlotEmpty(linger#func_7) @linger#func_7 {
        failed(y_32) -> failed22(y_32)
    }
failed22(z_33: Fault):
    end fault(z_33) hand(t_7)
bad23():
    ask rt.fail.BindingTerminated(linger#func_7) @linger#func_7 {
        failed(y_35) -> failed24(y_35)
    }
failed24(z_36: Fault):
    end fault(z_36) hand(t_7)
ok25():
    t_15: Empty+Object = load member.script.Peer.pinger(self_1)
    case t_15 {
        Empty() -> bad21()
        Full(o_34) -> got9(o_34)
    }
go26():
    ok_37: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_37 {
        false() -> bad23()
        true() -> ok25()
    }
chk27(z_38: &Task):
    plan_39: Empty+Reason = load rt.task_plan(z_38)
    case plan_39 {
        Empty() -> go26()
        Full(r_40) -> halt8(r_40)
    }
stopped28(z_43: Reason):
    end stop(z_43) hand(t_7)
deep29():
    ask rt.fail.CallDepth(linger#func_6) @linger#func_6 {
        failed(y_44) -> failed30(y_44)
    }
failed30(z_45: Fault):
    end fault(z_45) hand(t_7)
halt31(z_48: Reason):
    end stop(z_48) hand(t_7)
go32():
    park z_11 {
        resume(v_46) -> woke7(v_46),
        stop(why_47) -> stopped28(why_47),
        deep -> deep29()
    }
chk33(z_49: &Task):
    plan_50: Empty+Reason = load rt.task_plan(z_49)
    case plan_50 {
        Empty() -> go32()
        Full(r_51) -> halt31(r_51)
    }
go34():
    case ctx_0 {
        sync(i_52) -> go32()
        run(t_53) -> chk33(t_53)
    }
chk35(z_54: &Task):
    plan_55: Empty+Reason = load rt.task_plan(z_54)
    case plan_55 {
        Empty() -> go34()
        Full(r_56) -> halt6(r_56)
    }
failed36(z_60: Fault):
    end fault(z_60) hand(t_7)
bad37():
    ask rt.fail.SignalSourceGone(linger#func_5) @linger#func_5 {
        failed(y_61) -> failed38(y_61)
    }
failed38(z_62: Fault):
    end fault(z_62) hand(t_7)
ok39():
    ask task.wait_signal.Resource.changed(z_9) @linger#func_5 {
        waiting(y_10) -> waiting5(y_10)
        failed(y_59) -> failed36(y_59)
    }
bad40():
    ask rt.fail.SlotEmpty(linger#func_4) @linger#func_4 {
        failed(y_64) -> failed41(y_64)
    }
failed41(z_65: Fault):
    end fault(z_65) hand(t_7)
bad42():
    ask rt.fail.BindingTerminated(linger#func_4) @linger#func_4 {
        failed(y_67) -> failed43(y_67)
    }
failed43(z_68: Fault):
    end fault(z_68) hand(t_7)
ok44():
    t_8: Empty+Object = load member.script.Peer.pinger(self_1)
    case t_8 {
        Empty() -> bad40()
        Full(o_66) -> got4(o_66)
    }
go45():
    t_7: Task = pure view(z_5)
    ok_69: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_69 {
        false() -> bad42()
        true() -> ok44()
    }
chk46(z_70: &Task):
    plan_71: Empty+Reason = load rt.task_plan(z_70)
    case plan_71 {
        Empty() -> go45()
        Full(r_72) -> halt3(r_72)
    }
failed47(z_76: Fault):
    end fault(z_76)
bad48():
    ask rt.fail.SlotEmpty(linger#func_1) @linger#func_1 {
        failed(y_77) -> failed49(y_77)
    }
failed49(z_78: Fault):
    end fault(z_78)
bad50():
    ask rt.fail.BindingTerminated(linger#func_1) @linger#func_1 {
        failed(y_80) -> failed51(y_80)
    }
failed51(z_81: Fault):
    end fault(z_81)
ok52():
    t_2: Empty+script.Peer = load member.script.Peer.mate(self_1)
    case t_2 {
        Empty() -> bad48()
        Full(o_79) -> got1(o_79)
    }
}

script.Peer.start_linger(Ctx, script.Peer, Object, script.Peer) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object, mate_3: script.Peer):
    ok_37: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_37 {
        false() -> bad21()
        true() -> ok23()
    }
started1(z_7: Task[()]):
    case ctx_0 {
        sync(i_28) -> go15()
        run(t_29) -> chk16(t_29)
    }
halt2(z_8: Reason):
    o_9: Task = pure view(z_7)
    ask task.release(o_9) @ℓ {
        done() -> rel3()
    }
rel3():
    end stop(z_8)
done4():
    case ctx_0 {
        sync(i_21) -> go11()
        run(t_22) -> chk12(t_22)
    }
halt5(z_11: Reason):
    ask task.release(t_10) @ℓ {
        done() -> rel6()
    }
rel6():
    end stop(z_11)
rel7():
    case ctx_0 {
        sync(i_16) -> go9()
        run(t_17) -> chk10(t_17)
    }
halt8(z_12: Reason):
    end stop(z_12)
go9():
    end ok()
chk10(z_13: &Task):
    plan_14: Empty+Reason = load rt.task_plan(z_13)
    case plan_14 {
        Empty() -> go9()
        Full(r_15) -> halt8(r_15)
    }
go11():
    ask task.release(t_10) @ℓ {
        done() -> rel7()
    }
chk12(z_18: &Task):
    plan_19: Empty+Reason = load rt.task_plan(z_18)
    case plan_19 {
        Empty() -> go11()
        Full(r_20) -> halt5(r_20)
    }
failed13(z_24: Fault):
    ask task.release(t_10) @ℓ {
        done() -> rel14()
    }
rel14():
    end fault(z_24)
go15():
    t_10: Task = pure view(z_7)
    ask task.detach(t_10, self_1) @start_linger#func_5 {
        done() -> done4()
        failed(y_23) -> failed13(y_23)
    }
chk16(z_25: &Task):
    plan_26: Empty+Reason = load rt.task_plan(z_25)
    case plan_26 {
        Empty() -> go15()
        Full(r_27) -> halt2(r_27)
    }
failed17(z_31: Fault):
    end fault(z_31)
bad18():
    ask rt.fail.BindingTerminated(start_linger#func_2) @start_linger#func_2 {
        failed(y_32) -> failed19(y_32)
    }
failed19(z_33: Fault):
    end fault(z_33)
ok20():
    old_5: Empty+script.Peer = swap member.script.Peer.mate(self_1, Full(mate_3))
    ask task.start.script.Peer.linger(ctx_0, self_1) @start_linger#func_3 {
        started(y_6) -> started1(y_6)
        failed(y_30) -> failed17(y_30)
    }
bad21():
    ask rt.fail.BindingTerminated(start_linger#func_1) @start_linger#func_1 {
        failed(y_35) -> failed22(y_35)
    }
failed22(z_36: Fault):
    end fault(z_36)
ok23():
    old_4: Empty+Object = swap member.script.Peer.pinger(self_1, Full(pinger_2))
    ok_34: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_34 {
        false() -> bad18()
        true() -> ok20()
    }
}

script.Peer.extends.start_linger(Ctx, script.Peer, Object, script.Peer) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object, mate_3: script.Peer):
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
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    end fault(z_7)
ok5():
    call script.Peer.start_linger(ctx_0, self_1, pinger_2, mate_3) @ℓ {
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
    ask rt.fail.CallDepth(dive#func_3) @dive#func_3 {
        failed(y_16) -> failed10(y_16)
    }
failed10(z_17: Fault):
    end fault(z_17)
ok11():
    call script.Peer.dive(ctx_0, self_1, t_5, target_3) @dive#func_3 {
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
    ask rt.fail.ObjectFreed(dive#func_4) @dive#func_4 {
        failed(y_25) -> failed18(y_25)
    }
failed18(z_26: Fault):
    end fault(z_26)
ok19():
    ask engine.call.Object.notification(target_3, 13, false) @dive#func_4 {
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

script.Peer.extends.dive(Ctx, script.Peer, int, Object) -> () {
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
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    end fault(z_7)
ok5():
    call script.Peer.dive(ctx_0, self_1, k_2, target_3) @ℓ {
        ok() -> ok1()
        fault(y_4) -> fault2(y_4)
    }
}
