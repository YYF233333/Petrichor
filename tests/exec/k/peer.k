type Object = class
type Node = class extends Object
type script.Peer = class extends Node bound
type Task[R] = class
prim fitsInt(int, int, int) -> bool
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
request rt.fail.NarrowInt(Site) fails NarrowInt { failed(Fault) fault }
request rt.fail.SignalSourceGone(Site) fails SignalSourceGone { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request task.start.script.Peer.watch(Ctx, script.Peer) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.start.script.Peer.child(Ctx, script.Peer) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.start.script.Peer.linger(Ctx, script.Peer) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.detach(Task, script.Peer) borrow [0, 1] { done() failed(Fault) fault }
request task.release(Task) take [0] yields releases { done() }
request value.copy[Object](Object) borrow [0] { done(Object) failed(Fault) fault }
request value.drop[Object](Object) take [0] yields releases { done() }
request task.wait_signal.Node.ready(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request task.wait_signal.Resource.changed(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request engine.call.Object.notification(Object, int, bool) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed pre fitsInt(#1, -2147483648, 2147483647) else NarrowInt { ok() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Peer.var.n(Ctx, script.Peer) -> (int) delta 1 { ok fault stop }
contract script.Peer.class.attach(Ctx, script.Peer) -> () ctx sync final { ok fault }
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
contract script.Peer.dive(Ctx, script.Peer, int, &Object) -> () delta 1 { ok fault stop }
contract script.Peer.extends.dive(Ctx, script.Peer, int, Object) -> () ctx sync final { ok fault }
block script.Peer.var.n halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.var.n go2 uses [ctx_0, self_1]
block script.Peer.var.n chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Peer.class.attach ok1 uses [ctx_0, self_1]
block script.Peer.class.attach bad2 uses [ctx_0, self_1, z_3]
block script.Peer.class.attach ok4 uses [ctx_0, self_1, z_3] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.class.attach bad6 uses [ctx_0, self_1]
block script.Peer.class.attach ok8 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Peer.poke ok1 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke halt2 uses [pinger_2, ctx_0] facts [isRun(ctx_0)]
block script.Peer.poke rel3 uses [z_3, ctx_0] facts [isRun(ctx_0)]
block script.Peer.poke got4 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke halt5 uses [pinger_2, ctx_0] facts [isRun(ctx_0)]
block script.Peer.poke rel6 uses [z_6, ctx_0] facts [isRun(ctx_0)]
block script.Peer.poke rel7 uses [z_5]
block script.Peer.poke go8 uses [ctx_0, self_1, pinger_2, z_5]
block script.Peer.poke chk9 uses [ctx_0, self_1, pinger_2, z_5] facts [isRun(ctx_0)]
block script.Peer.poke bad10 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke failed11 uses [pinger_2]
block script.Peer.poke rel12 uses [z_13]
block script.Peer.poke bad13 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke failed14 uses [pinger_2]
block script.Peer.poke rel15 uses [z_16]
block script.Peer.poke ok16 uses [ctx_0, self_1, pinger_2] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.poke go17 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke chk18 uses [ctx_0, self_1, pinger_2] facts [isRun(ctx_0)]
block script.Peer.poke bad19 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke failed20 uses [pinger_2]
block script.Peer.poke rel21 uses [z_24]
block script.Peer.poke ok22 uses [ctx_0, self_1, pinger_2] facts [@rt.object_alive(pinger_2)]
block script.Peer.extends.poke ok1 uses [ctx_0, self_1]
block script.Peer.extends.poke bad3 uses [ctx_0, self_1, pinger_2]
block script.Peer.extends.poke failed4 uses [pinger_2]
block script.Peer.extends.poke ok5 uses [ctx_0, self_1, pinger_2] facts [depthOk(@rt.depth())]
block script.Peer.ping ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.ping halt2 uses [pinger_2, other_3, ctx_0] facts [isRun(ctx_0)]
block script.Peer.ping rel3 uses [pinger_2, z_4, ctx_0] facts [isRun(ctx_0)]
block script.Peer.ping rel4 uses [z_4, ctx_0] facts [isRun(ctx_0)]
block script.Peer.ping ok5 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.ping halt6 uses [pinger_2, other_3, ctx_0] facts [isRun(ctx_0)]
block script.Peer.ping rel7 uses [pinger_2, z_5, ctx_0] facts [isRun(ctx_0)]
block script.Peer.ping rel8 uses [z_5, ctx_0] facts [isRun(ctx_0)]
block script.Peer.ping halt9 uses [pinger_2, other_3, ctx_0] facts [isRun(ctx_0)]
block script.Peer.ping rel10 uses [pinger_2, z_6, ctx_0] facts [isRun(ctx_0)]
block script.Peer.ping rel11 uses [z_6, ctx_0] facts [isRun(ctx_0)]
block script.Peer.ping rel12 uses [pinger_2]
block script.Peer.ping go14 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.ping chk15 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Peer.ping go16 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.ping chk17 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Peer.ping bad18 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.ping failed19 uses [pinger_2, other_3]
block script.Peer.ping rel20 uses [pinger_2, z_18]
block script.Peer.ping rel21 uses [z_18]
block script.Peer.ping ok22 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.object_alive(other_3)]
block script.Peer.ping go23 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.ping chk24 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Peer.ping bad25 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.ping failed26 uses [pinger_2, other_3]
block script.Peer.ping rel27 uses [pinger_2, z_26]
block script.Peer.ping rel28 uses [z_26]
block script.Peer.ping ok29 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.object_alive(pinger_2)]
block script.Peer.extends.ping ok1 uses [ctx_0, self_1]
block script.Peer.extends.ping bad3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.extends.ping failed4 uses [pinger_2, other_3]
block script.Peer.extends.ping ok5 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Peer.watch got1 uses [ctx_0, self_1] borrows [z_3 slot]
block script.Peer.watch done2 uses [ctx_0, self_1]
block script.Peer.watch halt3 uses [z_5, ctx_0] facts [isRun(ctx_0)]
block script.Peer.watch ok4 uses [ctx_0, self_1, z_5]
block script.Peer.watch halt5 uses [z_5, ctx_0] facts [isRun(ctx_0)]
block script.Peer.watch got6 uses [ctx_0, self_1, z_5]
block script.Peer.watch waiting7 uses [ctx_0, self_1, z_5, t_10]
block script.Peer.watch halt8 uses [z_5, t_10, ctx_0] facts [isRun(ctx_0)]
block script.Peer.watch woke9 uses [ctx_0, self_1, z_5, t_10]
block script.Peer.watch halt10 uses [z_5, t_10, ctx_0] facts [isRun(ctx_0)]
block script.Peer.watch halt11 uses [z_5, t_10, ctx_0] facts [isRun(ctx_0)]
block script.Peer.watch go12 uses [ctx_0, self_1, z_5, t_10]
block script.Peer.watch chk13 uses [ctx_0, self_1, z_5, t_10] facts [isRun(ctx_0)]
block script.Peer.watch go14 uses [ctx_0, self_1, z_5, t_10, z_14]
block script.Peer.watch chk15 uses [ctx_0, self_1, z_5, t_10, z_14] facts [isRun(ctx_0)]
block script.Peer.watch stopped16 uses [z_5, t_10]
block script.Peer.watch deep17 uses [ctx_0, self_1, z_5, t_10, z_12]
block script.Peer.watch failed18 uses [z_5, t_10]
block script.Peer.watch halt19 uses [z_5, t_10, ctx_0] facts [isRun(ctx_0)]
block script.Peer.watch go20 uses [ctx_0, self_1, z_5, t_10, z_12]
block script.Peer.watch chk21 uses [ctx_0, self_1, z_5, t_10, z_12] facts [isRun(ctx_0)]
block script.Peer.watch go22 uses [ctx_0, self_1, z_5, t_10, z_12]
block script.Peer.watch chk23 uses [ctx_0, self_1, z_5, t_10, z_12] facts [isRun(ctx_0)]
block script.Peer.watch failed24 uses [z_5, t_10]
block script.Peer.watch bad25 uses [ctx_0, self_1, z_5, t_10]
block script.Peer.watch failed26 uses [z_5, t_10]
block script.Peer.watch ok27 uses [ctx_0, self_1, z_5, t_10] facts [@rt.object_alive(t_10)]
block script.Peer.watch bad28 uses [ctx_0, self_1, z_5]
block script.Peer.watch failed29 uses [z_5]
block script.Peer.watch bad30 uses [ctx_0, self_1, z_5]
block script.Peer.watch failed31 uses [z_5]
block script.Peer.watch ok32 uses [ctx_0, self_1, z_5] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.watch go33 uses [ctx_0, self_1, z_5]
block script.Peer.watch chk34 uses [ctx_0, self_1, z_5] facts [isRun(ctx_0)]
block script.Peer.watch bad35 uses [ctx_0, self_1, z_5]
block script.Peer.watch failed36 uses [z_5]
block script.Peer.watch ok37 uses [ctx_0, self_1, z_5] facts [@rt.object_alive(z_5)]
block script.Peer.watch go38 uses [ctx_0, self_1, z_5]
block script.Peer.watch chk39 uses [ctx_0, self_1, z_5] facts [isRun(ctx_0)]
block script.Peer.watch bad41 uses [ctx_0, self_1]
block script.Peer.watch bad43 uses [ctx_0, self_1]
block script.Peer.watch ok45 uses [ctx_0, self_1] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.start_watch started1 uses [ctx_0, self_1, src_3, old_4]
block script.Peer.start_watch halt2 uses [old_4, z_7, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_watch rel3 uses [old_4, z_8, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_watch rel4 uses [z_8, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_watch rel5 uses [z_8, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_watch done6 uses [ctx_0, self_1, src_3, old_4, t_12]
block script.Peer.start_watch halt7 uses [old_4, t_12, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_watch rel8 uses [old_4, z_13, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_watch rel9 uses [z_13, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_watch rel10 uses [z_13, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_watch rel11 uses [ctx_0, self_1, src_3, old_4]
block script.Peer.start_watch rel12 uses [ctx_0, self_1, src_3]
block script.Peer.start_watch halt13 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_watch go14 uses [ctx_0, self_1, src_3]
block script.Peer.start_watch chk15 uses [ctx_0, self_1, src_3] facts [isRun(ctx_0)]
block script.Peer.start_watch rel16 uses [ctx_0, self_1, src_3]
block script.Peer.start_watch go17 uses [ctx_0, self_1, src_3, old_4, t_12]
block script.Peer.start_watch chk18 uses [ctx_0, self_1, src_3, old_4, t_12] facts [isRun(ctx_0)]
block script.Peer.start_watch failed19 uses [old_4, t_12]
block script.Peer.start_watch rel20 uses [old_4, z_30]
block script.Peer.start_watch rel21 uses [z_30]
block script.Peer.start_watch rel22 uses [z_30]
block script.Peer.start_watch go23 uses [ctx_0, self_1, src_3, old_4, z_7]
block script.Peer.start_watch chk24 uses [ctx_0, self_1, src_3, old_4, z_7] facts [isRun(ctx_0)]
block script.Peer.start_watch failed25 uses [old_4]
block script.Peer.start_watch rel26 uses [z_39]
block script.Peer.start_watch rel27 uses [z_39]
block script.Peer.start_watch bad28 uses [ctx_0, self_1, src_3, old_4]
block script.Peer.start_watch failed29 uses [old_4]
block script.Peer.start_watch rel30 uses [z_43]
block script.Peer.start_watch rel31 uses [z_43]
block script.Peer.start_watch ok32 uses [ctx_0, self_1, src_3, old_4] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.start_watch bad33 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.start_watch failed34 uses [pinger_2]
block script.Peer.start_watch rel35 uses [z_48]
block script.Peer.start_watch ok36 uses [ctx_0, self_1, pinger_2, src_3] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.extends.start_watch ok1 uses [ctx_0, self_1, src_3]
block script.Peer.extends.start_watch bad3 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.extends.start_watch failed4 uses [pinger_2]
block script.Peer.extends.start_watch ok5 uses [ctx_0, self_1, pinger_2, src_3] facts [depthOk(@rt.depth())]
block script.Peer.child waiting1 uses [ctx_0, self_1, t_2]
block script.Peer.child halt2 uses [t_2, ctx_0] facts [isRun(ctx_0)]
block script.Peer.child woke3 uses [ctx_0, self_1, t_2]
block script.Peer.child halt4 uses [t_2, ctx_0] facts [isRun(ctx_0)]
block script.Peer.child halt5 uses [t_2, ctx_0] facts [isRun(ctx_0)]
block script.Peer.child go6 uses [ctx_0, self_1, t_2]
block script.Peer.child chk7 uses [ctx_0, self_1, t_2] facts [isRun(ctx_0)]
block script.Peer.child go8 uses [ctx_0, self_1, t_2, z_6]
block script.Peer.child chk9 uses [ctx_0, self_1, t_2, z_6] facts [isRun(ctx_0)]
block script.Peer.child stopped10 uses [t_2]
block script.Peer.child deep11 uses [ctx_0, self_1, t_2, z_4]
block script.Peer.child failed12 uses [t_2]
block script.Peer.child halt13 uses [t_2, ctx_0] facts [isRun(ctx_0)]
block script.Peer.child go14 uses [ctx_0, self_1, t_2, z_4]
block script.Peer.child chk15 uses [ctx_0, self_1, t_2, z_4] facts [isRun(ctx_0)]
block script.Peer.child go16 uses [ctx_0, self_1, t_2, z_4]
block script.Peer.child chk17 uses [ctx_0, self_1, t_2, z_4] facts [isRun(ctx_0)]
block script.Peer.child failed18 uses [t_2]
block script.Peer.child bad19 uses [ctx_0, self_1, t_2]
block script.Peer.child failed20 uses [t_2]
block script.Peer.child ok21 uses [ctx_0, self_1, t_2] facts [@rt.object_alive(t_2)]
block script.Peer.linger got1 uses [ctx_0, self_1]
block script.Peer.linger started2 uses [ctx_0, self_1]
block script.Peer.linger halt3 uses [z_5, ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger got4 uses [ctx_0, self_1, t_7] borrows [z_9 slot]
block script.Peer.linger done5 uses [ctx_0, self_1, t_7]
block script.Peer.linger halt6 uses [t_7, z_11, ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger waiting7 uses [ctx_0, self_1, t_7, z_11]
block script.Peer.linger halt8 uses [t_7, z_11, ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger woke9 uses [ctx_0, self_1, t_7, z_11]
block script.Peer.linger halt10 uses [t_7, z_11, ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger got11 uses [ctx_0, self_1, t_7, z_11] borrows [z_19 slot]
block script.Peer.linger done12 uses [ctx_0, self_1, t_7, z_11]
block script.Peer.linger halt13 uses [t_7, z_11, z_21, ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger ok14 uses [ctx_0, self_1, t_7, z_11, z_21]
block script.Peer.linger halt15 uses [t_7, z_11, z_21, ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger rel16 uses [ctx_0, self_1, t_7, z_11]
block script.Peer.linger rel17 uses [ctx_0, self_1, t_7]
block script.Peer.linger rel18 uses [ctx_0, self_1]
block script.Peer.linger halt19 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger go20 uses [ctx_0, self_1]
block script.Peer.linger chk21 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Peer.linger go22 uses [ctx_0, self_1, t_7, z_11, z_21]
block script.Peer.linger chk23 uses [ctx_0, self_1, t_7, z_11, z_21] facts [isRun(ctx_0)]
block script.Peer.linger bad24 uses [ctx_0, self_1, t_7, z_11, z_21]
block script.Peer.linger failed25 uses [t_7, z_11, z_21]
block script.Peer.linger ok26 uses [ctx_0, self_1, t_7, z_11, z_21] facts [@rt.object_alive(z_21)]
block script.Peer.linger go27 uses [ctx_0, self_1, t_7, z_11, z_21]
block script.Peer.linger chk28 uses [ctx_0, self_1, t_7, z_11, z_21] facts [isRun(ctx_0)]
block script.Peer.linger failed29 uses [t_7, z_11]
block script.Peer.linger bad30 uses [ctx_0, self_1, t_7, z_11]
block script.Peer.linger failed31 uses [t_7, z_11]
block script.Peer.linger bad32 uses [ctx_0, self_1, t_7, z_11]
block script.Peer.linger failed33 uses [t_7, z_11]
block script.Peer.linger ok34 uses [ctx_0, self_1, t_7, z_11] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.linger go35 uses [ctx_0, self_1, t_7, z_11, z_16]
block script.Peer.linger chk36 uses [ctx_0, self_1, t_7, z_11, z_16] facts [isRun(ctx_0)]
block script.Peer.linger stopped37 uses [t_7, z_11]
block script.Peer.linger deep38 uses [ctx_0, self_1, t_7, z_11, z_14]
block script.Peer.linger failed39 uses [t_7, z_11]
block script.Peer.linger halt40 uses [t_7, z_11, ctx_0] facts [isRun(ctx_0)]
block script.Peer.linger go41 uses [ctx_0, self_1, t_7, z_11, z_14]
block script.Peer.linger chk42 uses [ctx_0, self_1, t_7, z_11, z_14] facts [isRun(ctx_0)]
block script.Peer.linger go43 uses [ctx_0, self_1, t_7, z_11, z_14]
block script.Peer.linger chk44 uses [ctx_0, self_1, t_7, z_11, z_14] facts [isRun(ctx_0)]
block script.Peer.linger failed45 uses [t_7, z_11]
block script.Peer.linger bad46 uses [ctx_0, self_1, t_7, z_11]
block script.Peer.linger failed47 uses [t_7, z_11]
block script.Peer.linger ok48 uses [ctx_0, self_1, t_7, z_11] facts [@rt.object_alive(z_11)]
block script.Peer.linger go49 uses [ctx_0, self_1, t_7, z_11]
block script.Peer.linger chk50 uses [ctx_0, self_1, t_7, z_11] facts [isRun(ctx_0)]
block script.Peer.linger failed51 uses [t_7]
block script.Peer.linger bad52 uses [ctx_0, self_1, t_7]
block script.Peer.linger failed53 uses [t_7]
block script.Peer.linger bad54 uses [ctx_0, self_1, t_7]
block script.Peer.linger failed55 uses [t_7]
block script.Peer.linger ok56 uses [ctx_0, self_1, t_7] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.linger go57 uses [ctx_0, self_1, z_5]
block script.Peer.linger chk58 uses [ctx_0, self_1, z_5] facts [isRun(ctx_0)]
block script.Peer.linger bad60 uses [ctx_0, self_1]
block script.Peer.linger bad62 uses [ctx_0, self_1]
block script.Peer.linger ok64 uses [ctx_0, self_1] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.start_linger started1 uses [ctx_0, self_1, mate_3, old_4]
block script.Peer.start_linger halt2 uses [old_4, z_7, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_linger rel3 uses [old_4, z_8, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_linger rel4 uses [z_8, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_linger rel5 uses [z_8, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_linger done6 uses [ctx_0, self_1, mate_3, old_4, t_12]
block script.Peer.start_linger halt7 uses [old_4, t_12, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_linger rel8 uses [old_4, z_13, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_linger rel9 uses [z_13, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_linger rel10 uses [z_13, ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_linger rel11 uses [ctx_0, self_1, mate_3, old_4]
block script.Peer.start_linger rel12 uses [ctx_0, self_1, mate_3]
block script.Peer.start_linger halt13 uses [ctx_0] facts [isRun(ctx_0)]
block script.Peer.start_linger go14 uses [ctx_0, self_1, mate_3]
block script.Peer.start_linger chk15 uses [ctx_0, self_1, mate_3] facts [isRun(ctx_0)]
block script.Peer.start_linger rel16 uses [ctx_0, self_1, mate_3]
block script.Peer.start_linger go17 uses [ctx_0, self_1, mate_3, old_4, t_12]
block script.Peer.start_linger chk18 uses [ctx_0, self_1, mate_3, old_4, t_12] facts [isRun(ctx_0)]
block script.Peer.start_linger failed19 uses [old_4, t_12]
block script.Peer.start_linger rel20 uses [old_4, z_30]
block script.Peer.start_linger rel21 uses [z_30]
block script.Peer.start_linger rel22 uses [z_30]
block script.Peer.start_linger go23 uses [ctx_0, self_1, mate_3, old_4, z_7]
block script.Peer.start_linger chk24 uses [ctx_0, self_1, mate_3, old_4, z_7] facts [isRun(ctx_0)]
block script.Peer.start_linger failed25 uses [old_4]
block script.Peer.start_linger rel26 uses [z_39]
block script.Peer.start_linger rel27 uses [z_39]
block script.Peer.start_linger bad28 uses [ctx_0, self_1, mate_3, old_4]
block script.Peer.start_linger failed29 uses [old_4]
block script.Peer.start_linger rel30 uses [z_43]
block script.Peer.start_linger rel31 uses [z_43]
block script.Peer.start_linger ok32 uses [ctx_0, self_1, mate_3, old_4] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.start_linger bad33 uses [ctx_0, self_1, pinger_2, mate_3]
block script.Peer.start_linger failed34 uses [pinger_2]
block script.Peer.start_linger rel35 uses [z_48]
block script.Peer.start_linger ok36 uses [ctx_0, self_1, pinger_2, mate_3] facts [@rt.binding_live.script.Peer(self_1)]
block script.Peer.extends.start_linger ok1 uses [ctx_0, self_1, mate_3]
block script.Peer.extends.start_linger bad3 uses [ctx_0, self_1, pinger_2, mate_3]
block script.Peer.extends.start_linger failed4 uses [pinger_2]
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
block script.Peer.extends.dive fault2 uses [target_3]
block script.Peer.extends.dive bad3 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.extends.dive failed4 uses [target_3]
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

script.Peer.class.attach(Ctx, script.Peer) -> () {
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
        false() -> bad19()
        true() -> ok22()
    }
ok1():
    case ctx_0 {
        sync(i_21) -> go17()
        run(t_22) -> chk18(t_22)
    }
halt2(z_3: Reason):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel3()
    }
rel3():
    end stop(z_3)
got4(z_5: int):
    case ctx_0 {
        sync(i_10) -> go8()
        run(t_11) -> chk9(t_11)
    }
halt5(z_6: Reason):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel6()
    }
rel6():
    end stop(z_6)
rel7():
    end ok(z_5)
go8():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel7()
    }
chk9(z_7: &Task):
    plan_8: Empty+Reason = load rt.task_plan(z_7)
    case plan_8 {
        Empty() -> go8()
        Full(r_9) -> halt5(r_9)
    }
bad10():
    ask rt.fail.SlotEmpty(poke#func_2) @poke#func_2 {
        failed(y_12) -> failed11(y_12)
    }
failed11(z_13: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel12()
    }
rel12():
    end fault(z_13)
bad13():
    ask rt.fail.BindingTerminated(poke#func_2) @poke#func_2 {
        failed(y_15) -> failed14(y_15)
    }
failed14(z_16: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel15()
    }
rel15():
    end fault(z_16)
ok16():
    t_4: Empty+int = load member.script.Peer.n(self_1)
    case t_4 {
        Empty() -> bad10()
        Full(o_14) -> got4(o_14)
    }
go17():
    ok_17: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_17 {
        false() -> bad13()
        true() -> ok16()
    }
chk18(z_18: &Task):
    plan_19: Empty+Reason = load rt.task_plan(z_18)
    case plan_19 {
        Empty() -> go17()
        Full(r_20) -> halt2(r_20)
    }
bad19():
    ask rt.fail.ObjectFreed(poke#func_1) @poke#func_1 {
        failed(y_23) -> failed20(y_23)
    }
failed20(z_24: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel21()
    }
rel21():
    end fault(z_24)
ok22():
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
    end fault(z_8) hand(pinger_2)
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
        false() -> bad25()
        true() -> ok29()
    }
ok1():
    case ctx_0 {
        sync(i_23) -> go23()
        run(t_24) -> chk24(t_24)
    }
halt2(z_4: Reason):
    ask value.drop[Object](other_3) @ℓ {
        done() -> rel3()
    }
rel3():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel4()
    }
rel4():
    end stop(z_4)
ok5():
    case ctx_0 {
        sync(i_15) -> go16()
        run(t_16) -> chk17(t_16)
    }
halt6(z_5: Reason):
    ask value.drop[Object](other_3) @ℓ {
        done() -> rel7()
    }
rel7():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel8()
    }
rel8():
    end stop(z_5)
halt9(z_6: Reason):
    ask value.drop[Object](other_3) @ℓ {
        done() -> rel10()
    }
rel10():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel11()
    }
rel11():
    end stop(z_6)
rel12():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel13()
    }
rel13():
    end ok()
go14():
    ask value.drop[Object](other_3) @ℓ {
        done() -> rel12()
    }
chk15(z_7: &Task):
    plan_8: Empty+Reason = load rt.task_plan(z_7)
    case plan_8 {
        Empty() -> go14()
        Full(r_9) -> halt9(r_9)
    }
go16():
    case ctx_0 {
        sync(i_10) -> go14()
        run(t_11) -> chk15(t_11)
    }
chk17(z_12: &Task):
    plan_13: Empty+Reason = load rt.task_plan(z_12)
    case plan_13 {
        Empty() -> go16()
        Full(r_14) -> halt6(r_14)
    }
bad18():
    ask rt.fail.ObjectFreed(ping#func_2) @ping#func_2 {
        failed(y_17) -> failed19(y_17)
    }
failed19(z_18: Fault):
    ask value.drop[Object](other_3) @ℓ {
        done() -> rel20()
    }
rel20():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel21()
    }
rel21():
    end fault(z_18)
ok22():
    ask engine.call.Object.notification(other_3, 0, false) @ping#func_2 {
        ok() -> ok5()
    }
go23():
    ok_19: bool = check @rt.object_alive(other_3)
    case ok_19 {
        false() -> bad18()
        true() -> ok22()
    }
chk24(z_20: &Task):
    plan_21: Empty+Reason = load rt.task_plan(z_20)
    case plan_21 {
        Empty() -> go23()
        Full(r_22) -> halt2(r_22)
    }
bad25():
    ask rt.fail.ObjectFreed(ping#func_1) @ping#func_1 {
        failed(y_25) -> failed26(y_25)
    }
failed26(z_26: Fault):
    ask value.drop[Object](other_3) @ℓ {
        done() -> rel27()
    }
rel27():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel28()
    }
rel28():
    end fault(z_26)
ok29():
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
    end fault(z_7) hand(pinger_2, other_3)
ok5():
    call script.Peer.ping(ctx_0, self_1, pinger_2, other_3) @ℓ {
        ok() -> ok1()
        fault(y_4) -> fault2(y_4)
    }
}

script.Peer.watch(Ctx, script.Peer) -> () {
start0(ctx_0: Ctx, self_1: script.Peer):
    ok_74: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_74 {
        false() -> bad43()
        true() -> ok45()
    }
got1(z_3: &Object):
    ask value.copy[Object](z_3) @watch#func_1 {
        done(y_4) -> done2(y_4)
        failed(y_67) -> failed40(y_67)
    }
done2(z_5: Object):
    case ctx_0 {
        sync(i_65) -> go38()
        run(t_66) -> chk39(t_66)
    }
halt3(z_6: Reason):
    end stop(z_6) hand(z_5)
ok4():
    case ctx_0 {
        sync(i_57) -> go33()
        run(t_58) -> chk34(t_58)
    }
halt5(z_7: Reason):
    end stop(z_7) hand(z_5)
got6(z_9: Node):
    t_10: Object = pure view(z_9)
    ok_47: bool = check @rt.object_alive(t_10)
    case ok_47 {
        false() -> bad25()
        true() -> ok27()
    }
waiting7(z_12: Ticket[()]):
    case ctx_0 {
        sync(i_41) -> go22()
        run(t_42) -> chk23(t_42)
    }
halt8(z_13: Reason):
    end stop(z_13) hand(z_5, t_10)
woke9(z_14: ()):
    case ctx_0 {
        sync(i_25) -> go14()
        run(t_26) -> chk15(t_26)
    }
halt10(z_15: Reason):
    end stop(z_15) hand(z_5, t_10)
halt11(z_16: Reason):
    end stop(z_16) hand(z_5, t_10)
go12():
    end ok() hand(z_5, t_10)
chk13(z_17: &Task):
    plan_18: Empty+Reason = load rt.task_plan(z_17)
    case plan_18 {
        Empty() -> go12()
        Full(r_19) -> halt11(r_19)
    }
go14():
    case ctx_0 {
        sync(i_20) -> go12()
        run(t_21) -> chk13(t_21)
    }
chk15(z_22: &Task):
    plan_23: Empty+Reason = load rt.task_plan(z_22)
    case plan_23 {
        Empty() -> go14()
        Full(r_24) -> halt10(r_24)
    }
stopped16(z_27: Reason):
    end stop(z_27) hand(z_5, t_10)
deep17():
    ask rt.fail.CallDepth(watch#func_6) @watch#func_6 {
        failed(y_28) -> failed18(y_28)
    }
failed18(z_29: Fault):
    end fault(z_29) hand(z_5, t_10)
halt19(z_32: Reason):
    end stop(z_32) hand(z_5, t_10)
go20():
    park z_12 {
        resume(v_30) -> woke9(v_30),
        stop(why_31) -> stopped16(why_31),
        deep -> deep17()
    }
chk21(z_33: &Task):
    plan_34: Empty+Reason = load rt.task_plan(z_33)
    case plan_34 {
        Empty() -> go20()
        Full(r_35) -> halt19(r_35)
    }
go22():
    case ctx_0 {
        sync(i_36) -> go20()
        run(t_37) -> chk21(t_37)
    }
chk23(z_38: &Task):
    plan_39: Empty+Reason = load rt.task_plan(z_38)
    case plan_39 {
        Empty() -> go22()
        Full(r_40) -> halt8(r_40)
    }
failed24(z_44: Fault):
    end fault(z_44) hand(z_5, t_10)
bad25():
    ask rt.fail.SignalSourceGone(watch#func_5) @watch#func_5 {
        failed(y_45) -> failed26(y_45)
    }
failed26(z_46: Fault):
    end fault(z_46) hand(z_5, t_10)
ok27():
    ask task.wait_signal.Node.ready(t_10) @watch#func_5 {
        waiting(y_11) -> waiting7(y_11)
        failed(y_43) -> failed24(y_43)
    }
bad28():
    ask rt.fail.SlotEmpty(watch#func_3) @watch#func_3 {
        failed(y_48) -> failed29(y_48)
    }
failed29(z_49: Fault):
    end fault(z_49) hand(z_5)
bad30():
    ask rt.fail.BindingTerminated(watch#func_3) @watch#func_3 {
        failed(y_51) -> failed31(y_51)
    }
failed31(z_52: Fault):
    end fault(z_52) hand(z_5)
ok32():
    t_8: Empty+Node = load member.script.Peer.src(self_1)
    case t_8 {
        Empty() -> bad28()
        Full(o_50) -> got6(o_50)
    }
go33():
    ok_53: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_53 {
        false() -> bad30()
        true() -> ok32()
    }
chk34(z_54: &Task):
    plan_55: Empty+Reason = load rt.task_plan(z_54)
    case plan_55 {
        Empty() -> go33()
        Full(r_56) -> halt5(r_56)
    }
bad35():
    ask rt.fail.ObjectFreed(watch#func_2) @watch#func_2 {
        failed(y_59) -> failed36(y_59)
    }
failed36(z_60: Fault):
    end fault(z_60) hand(z_5)
ok37():
    ask engine.call.Object.notification(z_5, 77, false) @watch#func_2 {
        ok() -> ok4()
    }
go38():
    ok_61: bool = check @rt.object_alive(z_5)
    case ok_61 {
        false() -> bad35()
        true() -> ok37()
    }
chk39(z_62: &Task):
    plan_63: Empty+Reason = load rt.task_plan(z_62)
    case plan_63 {
        Empty() -> go38()
        Full(r_64) -> halt3(r_64)
    }
failed40(z_68: Fault):
    end fault(z_68)
bad41():
    ask rt.fail.SlotEmpty(watch#func_1) @watch#func_1 {
        failed(y_69) -> failed42(y_69)
    }
failed42(z_70: Fault):
    end fault(z_70)
bad43():
    ask rt.fail.BindingTerminated(watch#func_1) @watch#func_1 {
        failed(y_72) -> failed44(y_72)
    }
failed44(z_73: Fault):
    end fault(z_73)
ok45():
    t_2: Empty+&Object = load member.script.Peer.pinger(self_1)
    case t_2 {
        Empty() -> bad41()
        Full(o_71) -> got1(o_71)
    }
}

script.Peer.start_watch(Ctx, script.Peer, Object, Node) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object, src_3: Node):
    ok_49: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_49 {
        false() -> bad33()
        true() -> ok36()
    }
started1(z_7: Task[()]):
    case ctx_0 {
        sync(i_36) -> go23()
        run(t_37) -> chk24(t_37)
    }
halt2(z_8: Reason):
    o_11: Task = pure view(z_7)
    ask task.release(o_11) @ℓ {
        done() -> rel3()
    }
rel3():
    case old_4 {
        Empty() -> rel4()
        Full(o_10) -> rel5(o_10)
    }
rel4():
    end stop(z_8)
rel5(o_9: Object):
    ask value.drop[Object](o_9) @ℓ {
        done() -> rel4()
    }
done6():
    case ctx_0 {
        sync(i_27) -> go17()
        run(t_28) -> chk18(t_28)
    }
halt7(z_13: Reason):
    ask task.release(t_12) @ℓ {
        done() -> rel8()
    }
rel8():
    case old_4 {
        Empty() -> rel9()
        Full(o_15) -> rel10(o_15)
    }
rel9():
    end stop(z_13)
rel10(o_14: Object):
    ask value.drop[Object](o_14) @ℓ {
        done() -> rel9()
    }
rel11():
    case old_4 {
        Empty() -> rel12()
        Full(o_23) -> rel16(o_23)
    }
rel12():
    case ctx_0 {
        sync(i_20) -> go14()
        run(t_21) -> chk15(t_21)
    }
halt13(z_16: Reason):
    end stop(z_16)
go14():
    end ok()
chk15(z_17: &Task):
    plan_18: Empty+Reason = load rt.task_plan(z_17)
    case plan_18 {
        Empty() -> go14()
        Full(r_19) -> halt13(r_19)
    }
rel16(o_22: Object):
    ask value.drop[Object](o_22) @ℓ {
        done() -> rel12()
    }
go17():
    ask task.release(t_12) @ℓ {
        done() -> rel11()
    }
chk18(z_24: &Task):
    plan_25: Empty+Reason = load rt.task_plan(z_24)
    case plan_25 {
        Empty() -> go17()
        Full(r_26) -> halt7(r_26)
    }
failed19(z_30: Fault):
    ask task.release(t_12) @ℓ {
        done() -> rel20()
    }
rel20():
    case old_4 {
        Empty() -> rel21()
        Full(o_32) -> rel22(o_32)
    }
rel21():
    end fault(z_30)
rel22(o_31: Object):
    ask value.drop[Object](o_31) @ℓ {
        done() -> rel21()
    }
go23():
    t_12: Task = pure view(z_7)
    ask task.detach(t_12, self_1) @start_watch#func_5 {
        done() -> done6()
        failed(y_29) -> failed19(y_29)
    }
chk24(z_33: &Task):
    plan_34: Empty+Reason = load rt.task_plan(z_33)
    case plan_34 {
        Empty() -> go23()
        Full(r_35) -> halt2(r_35)
    }
failed25(z_39: Fault):
    case old_4 {
        Empty() -> rel26()
        Full(o_41) -> rel27(o_41)
    }
rel26():
    end fault(z_39)
rel27(o_40: Object):
    ask value.drop[Object](o_40) @ℓ {
        done() -> rel26()
    }
bad28():
    ask rt.fail.BindingTerminated(start_watch#func_2) @start_watch#func_2 {
        failed(y_42) -> failed29(y_42)
    }
failed29(z_43: Fault):
    case old_4 {
        Empty() -> rel30()
        Full(o_45) -> rel31(o_45)
    }
rel30():
    end fault(z_43)
rel31(o_44: Object):
    ask value.drop[Object](o_44) @ℓ {
        done() -> rel30()
    }
ok32():
    old_5: Empty+Node = swap member.script.Peer.src(self_1, Full(src_3))
    ask task.start.script.Peer.watch(ctx_0, self_1) @start_watch#func_3 {
        started(y_6) -> started1(y_6)
        failed(y_38) -> failed25(y_38)
    }
bad33():
    ask rt.fail.BindingTerminated(start_watch#func_1) @start_watch#func_1 {
        failed(y_47) -> failed34(y_47)
    }
failed34(z_48: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel35()
    }
rel35():
    end fault(z_48)
ok36():
    old_4: Empty+Object = swap member.script.Peer.pinger(self_1, Full(pinger_2))
    ok_46: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_46 {
        false() -> bad28()
        true() -> ok32()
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
    end fault(z_7) hand(pinger_2)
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
    end stop(z_5) hand(t_2)
woke3(z_6: ()):
    case ctx_0 {
        sync(i_17) -> go8()
        run(t_18) -> chk9(t_18)
    }
halt4(z_7: Reason):
    end stop(z_7) hand(t_2)
halt5(z_8: Reason):
    end stop(z_8) hand(t_2)
go6():
    end ok() hand(t_2)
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
    end stop(z_19) hand(t_2)
deep11():
    ask rt.fail.CallDepth(child#func_3) @child#func_3 {
        failed(y_20) -> failed12(y_20)
    }
failed12(z_21: Fault):
    end fault(z_21) hand(t_2)
halt13(z_24: Reason):
    end stop(z_24) hand(t_2)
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
    end fault(z_36) hand(t_2)
bad19():
    ask rt.fail.SignalSourceGone(child#func_2) @child#func_2 {
        failed(y_37) -> failed20(y_37)
    }
failed20(z_38: Fault):
    end fault(z_38) hand(t_2)
ok21():
    ask task.wait_signal.Node.ready(t_2) @child#func_2 {
        waiting(y_3) -> waiting1(y_3)
        failed(y_35) -> failed18(y_35)
    }
}

script.Peer.linger(Ctx, script.Peer) -> () {
start0(ctx_0: Ctx, self_1: script.Peer):
    ok_102: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_102 {
        false() -> bad62()
        true() -> ok64()
    }
got1(z_3: script.Peer):
    ask task.start.script.Peer.child(ctx_0, z_3) @linger#func_2 {
        started(y_4) -> started2(y_4)
        failed(y_95) -> failed59(y_95)
    }
started2(z_5: Task[()]):
    case ctx_0 {
        sync(i_93) -> go57()
        run(t_94) -> chk58(t_94)
    }
halt3(z_6: Reason):
    end stop(z_6) hand(z_5)
got4(z_9: &Object):
    ask value.copy[Object](z_9) @linger#func_4 {
        done(y_10) -> done5(y_10)
        failed(y_82) -> failed51(y_82)
    }
done5(z_11: Object):
    case ctx_0 {
        sync(i_80) -> go49()
        run(t_81) -> chk50(t_81)
    }
halt6(z_12: Reason):
    end stop(z_12) hand(t_7, z_11)
waiting7(z_14: Ticket[()]):
    case ctx_0 {
        sync(i_70) -> go43()
        run(t_71) -> chk44(t_71)
    }
halt8(z_15: Reason):
    end stop(z_15) hand(t_7, z_11)
woke9(z_16: ()):
    case ctx_0 {
        sync(i_54) -> go35()
        run(t_55) -> chk36(t_55)
    }
halt10(z_17: Reason):
    end stop(z_17) hand(t_7, z_11)
got11(z_19: &Object):
    ask value.copy[Object](z_19) @linger#func_7 {
        done(y_20) -> done12(y_20)
        failed(y_43) -> failed29(y_43)
    }
done12(z_21: Object):
    case ctx_0 {
        sync(i_41) -> go27()
        run(t_42) -> chk28(t_42)
    }
halt13(z_22: Reason):
    end stop(z_22) hand(t_7, z_11, z_21)
ok14():
    case ctx_0 {
        sync(i_33) -> go22()
        run(t_34) -> chk23(t_34)
    }
halt15(z_23: Reason):
    end stop(z_23) hand(t_7, z_11, z_21)
rel16():
    ask value.drop[Object](z_11) @ℓ {
        done() -> rel17()
    }
rel17():
    ask task.release(t_7) @ℓ {
        done() -> rel18()
    }
rel18():
    case ctx_0 {
        sync(i_28) -> go20()
        run(t_29) -> chk21(t_29)
    }
halt19(z_24: Reason):
    end stop(z_24)
go20():
    end ok()
chk21(z_25: &Task):
    plan_26: Empty+Reason = load rt.task_plan(z_25)
    case plan_26 {
        Empty() -> go20()
        Full(r_27) -> halt19(r_27)
    }
go22():
    ask value.drop[Object](z_21) @ℓ {
        done() -> rel16()
    }
chk23(z_30: &Task):
    plan_31: Empty+Reason = load rt.task_plan(z_30)
    case plan_31 {
        Empty() -> go22()
        Full(r_32) -> halt15(r_32)
    }
bad24():
    ask rt.fail.ObjectFreed(linger#func_8) @linger#func_8 {
        failed(y_35) -> failed25(y_35)
    }
failed25(z_36: Fault):
    end fault(z_36) hand(t_7, z_11, z_21)
ok26():
    ask engine.call.Object.notification(z_21, 77, false) @linger#func_8 {
        ok() -> ok14()
    }
go27():
    ok_37: bool = check @rt.object_alive(z_21)
    case ok_37 {
        false() -> bad24()
        true() -> ok26()
    }
chk28(z_38: &Task):
    plan_39: Empty+Reason = load rt.task_plan(z_38)
    case plan_39 {
        Empty() -> go27()
        Full(r_40) -> halt13(r_40)
    }
failed29(z_44: Fault):
    end fault(z_44) hand(t_7, z_11)
bad30():
    ask rt.fail.SlotEmpty(linger#func_7) @linger#func_7 {
        failed(y_45) -> failed31(y_45)
    }
failed31(z_46: Fault):
    end fault(z_46) hand(t_7, z_11)
bad32():
    ask rt.fail.BindingTerminated(linger#func_7) @linger#func_7 {
        failed(y_48) -> failed33(y_48)
    }
failed33(z_49: Fault):
    end fault(z_49) hand(t_7, z_11)
ok34():
    t_18: Empty+&Object = load member.script.Peer.pinger(self_1)
    case t_18 {
        Empty() -> bad30()
        Full(o_47) -> got11(o_47)
    }
go35():
    ok_50: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_50 {
        false() -> bad32()
        true() -> ok34()
    }
chk36(z_51: &Task):
    plan_52: Empty+Reason = load rt.task_plan(z_51)
    case plan_52 {
        Empty() -> go35()
        Full(r_53) -> halt10(r_53)
    }
stopped37(z_56: Reason):
    end stop(z_56) hand(t_7, z_11)
deep38():
    ask rt.fail.CallDepth(linger#func_6) @linger#func_6 {
        failed(y_57) -> failed39(y_57)
    }
failed39(z_58: Fault):
    end fault(z_58) hand(t_7, z_11)
halt40(z_61: Reason):
    end stop(z_61) hand(t_7, z_11)
go41():
    park z_14 {
        resume(v_59) -> woke9(v_59),
        stop(why_60) -> stopped37(why_60),
        deep -> deep38()
    }
chk42(z_62: &Task):
    plan_63: Empty+Reason = load rt.task_plan(z_62)
    case plan_63 {
        Empty() -> go41()
        Full(r_64) -> halt40(r_64)
    }
go43():
    case ctx_0 {
        sync(i_65) -> go41()
        run(t_66) -> chk42(t_66)
    }
chk44(z_67: &Task):
    plan_68: Empty+Reason = load rt.task_plan(z_67)
    case plan_68 {
        Empty() -> go43()
        Full(r_69) -> halt8(r_69)
    }
failed45(z_73: Fault):
    end fault(z_73) hand(t_7, z_11)
bad46():
    ask rt.fail.SignalSourceGone(linger#func_5) @linger#func_5 {
        failed(y_74) -> failed47(y_74)
    }
failed47(z_75: Fault):
    end fault(z_75) hand(t_7, z_11)
ok48():
    ask task.wait_signal.Resource.changed(z_11) @linger#func_5 {
        waiting(y_13) -> waiting7(y_13)
        failed(y_72) -> failed45(y_72)
    }
go49():
    ok_76: bool = check @rt.object_alive(z_11)
    case ok_76 {
        false() -> bad46()
        true() -> ok48()
    }
chk50(z_77: &Task):
    plan_78: Empty+Reason = load rt.task_plan(z_77)
    case plan_78 {
        Empty() -> go49()
        Full(r_79) -> halt6(r_79)
    }
failed51(z_83: Fault):
    end fault(z_83) hand(t_7)
bad52():
    ask rt.fail.SlotEmpty(linger#func_4) @linger#func_4 {
        failed(y_84) -> failed53(y_84)
    }
failed53(z_85: Fault):
    end fault(z_85) hand(t_7)
bad54():
    ask rt.fail.BindingTerminated(linger#func_4) @linger#func_4 {
        failed(y_87) -> failed55(y_87)
    }
failed55(z_88: Fault):
    end fault(z_88) hand(t_7)
ok56():
    t_8: Empty+&Object = load member.script.Peer.pinger(self_1)
    case t_8 {
        Empty() -> bad52()
        Full(o_86) -> got4(o_86)
    }
go57():
    t_7: Task = pure view(z_5)
    ok_89: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_89 {
        false() -> bad54()
        true() -> ok56()
    }
chk58(z_90: &Task):
    plan_91: Empty+Reason = load rt.task_plan(z_90)
    case plan_91 {
        Empty() -> go57()
        Full(r_92) -> halt3(r_92)
    }
failed59(z_96: Fault):
    end fault(z_96)
bad60():
    ask rt.fail.SlotEmpty(linger#func_1) @linger#func_1 {
        failed(y_97) -> failed61(y_97)
    }
failed61(z_98: Fault):
    end fault(z_98)
bad62():
    ask rt.fail.BindingTerminated(linger#func_1) @linger#func_1 {
        failed(y_100) -> failed63(y_100)
    }
failed63(z_101: Fault):
    end fault(z_101)
ok64():
    t_2: Empty+script.Peer = load member.script.Peer.mate(self_1)
    case t_2 {
        Empty() -> bad60()
        Full(o_99) -> got1(o_99)
    }
}

script.Peer.start_linger(Ctx, script.Peer, Object, script.Peer) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object, mate_3: script.Peer):
    ok_49: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_49 {
        false() -> bad33()
        true() -> ok36()
    }
started1(z_7: Task[()]):
    case ctx_0 {
        sync(i_36) -> go23()
        run(t_37) -> chk24(t_37)
    }
halt2(z_8: Reason):
    o_11: Task = pure view(z_7)
    ask task.release(o_11) @ℓ {
        done() -> rel3()
    }
rel3():
    case old_4 {
        Empty() -> rel4()
        Full(o_10) -> rel5(o_10)
    }
rel4():
    end stop(z_8)
rel5(o_9: Object):
    ask value.drop[Object](o_9) @ℓ {
        done() -> rel4()
    }
done6():
    case ctx_0 {
        sync(i_27) -> go17()
        run(t_28) -> chk18(t_28)
    }
halt7(z_13: Reason):
    ask task.release(t_12) @ℓ {
        done() -> rel8()
    }
rel8():
    case old_4 {
        Empty() -> rel9()
        Full(o_15) -> rel10(o_15)
    }
rel9():
    end stop(z_13)
rel10(o_14: Object):
    ask value.drop[Object](o_14) @ℓ {
        done() -> rel9()
    }
rel11():
    case old_4 {
        Empty() -> rel12()
        Full(o_23) -> rel16(o_23)
    }
rel12():
    case ctx_0 {
        sync(i_20) -> go14()
        run(t_21) -> chk15(t_21)
    }
halt13(z_16: Reason):
    end stop(z_16)
go14():
    end ok()
chk15(z_17: &Task):
    plan_18: Empty+Reason = load rt.task_plan(z_17)
    case plan_18 {
        Empty() -> go14()
        Full(r_19) -> halt13(r_19)
    }
rel16(o_22: Object):
    ask value.drop[Object](o_22) @ℓ {
        done() -> rel12()
    }
go17():
    ask task.release(t_12) @ℓ {
        done() -> rel11()
    }
chk18(z_24: &Task):
    plan_25: Empty+Reason = load rt.task_plan(z_24)
    case plan_25 {
        Empty() -> go17()
        Full(r_26) -> halt7(r_26)
    }
failed19(z_30: Fault):
    ask task.release(t_12) @ℓ {
        done() -> rel20()
    }
rel20():
    case old_4 {
        Empty() -> rel21()
        Full(o_32) -> rel22(o_32)
    }
rel21():
    end fault(z_30)
rel22(o_31: Object):
    ask value.drop[Object](o_31) @ℓ {
        done() -> rel21()
    }
go23():
    t_12: Task = pure view(z_7)
    ask task.detach(t_12, self_1) @start_linger#func_5 {
        done() -> done6()
        failed(y_29) -> failed19(y_29)
    }
chk24(z_33: &Task):
    plan_34: Empty+Reason = load rt.task_plan(z_33)
    case plan_34 {
        Empty() -> go23()
        Full(r_35) -> halt2(r_35)
    }
failed25(z_39: Fault):
    case old_4 {
        Empty() -> rel26()
        Full(o_41) -> rel27(o_41)
    }
rel26():
    end fault(z_39)
rel27(o_40: Object):
    ask value.drop[Object](o_40) @ℓ {
        done() -> rel26()
    }
bad28():
    ask rt.fail.BindingTerminated(start_linger#func_2) @start_linger#func_2 {
        failed(y_42) -> failed29(y_42)
    }
failed29(z_43: Fault):
    case old_4 {
        Empty() -> rel30()
        Full(o_45) -> rel31(o_45)
    }
rel30():
    end fault(z_43)
rel31(o_44: Object):
    ask value.drop[Object](o_44) @ℓ {
        done() -> rel30()
    }
ok32():
    old_5: Empty+script.Peer = swap member.script.Peer.mate(self_1, Full(mate_3))
    ask task.start.script.Peer.linger(ctx_0, self_1) @start_linger#func_3 {
        started(y_6) -> started1(y_6)
        failed(y_38) -> failed25(y_38)
    }
bad33():
    ask rt.fail.BindingTerminated(start_linger#func_1) @start_linger#func_1 {
        failed(y_47) -> failed34(y_47)
    }
failed34(z_48: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel35()
    }
rel35():
    end fault(z_48)
ok36():
    old_4: Empty+Object = swap member.script.Peer.pinger(self_1, Full(pinger_2))
    ok_46: bool = check @rt.binding_live.script.Peer(self_1)
    case ok_46 {
        false() -> bad28()
        true() -> ok32()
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
    end fault(z_7) hand(pinger_2)
ok5():
    call script.Peer.start_linger(ctx_0, self_1, pinger_2, mate_3) @ℓ {
        ok() -> ok1()
        fault(y_4) -> fault2(y_4)
    }
}

script.Peer.dive(Ctx, script.Peer, int, &Object) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, k_2: int, target_3: &Object):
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
    end ok() hand(target_3)
fault2(z_5: Fault):
    end fault(z_5) hand(target_3)
bad3():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    end fault(z_7) hand(target_3)
ok5():
    call script.Peer.dive(ctx_0, self_1, k_2, target_3) @ℓ {
        ok() -> ok1()
        fault(y_4) -> fault2(y_4)
    }
}
