type Object = class
type Node = class extends Object
type script.Rebind = class extends Node bound
type Task[R] = class
prim fitsInt(int, int, int) -> bool
storage member.script.Rebind.n(script.Rebind): int shared pre @rt.binding_live.script.Rebind(#0) else BindingTerminated empty SlotEmpty
storage member.script.Rebind.mate(script.Rebind): script.Rebind shared pre @rt.binding_live.script.Rebind(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Rebind(script.Rebind): bool ro shared empty BindingTerminated
storage rt.object_alive(Object): bool ro shared
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request rt.fail.NarrowInt(Site) fails NarrowInt { failed(Fault) fault }
request rt.fail.SignalSourceGone(Site) fails SignalSourceGone { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request task.start.script.Rebind.mark(Ctx, script.Rebind) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.start.script.Rebind.linger(Ctx, script.Rebind) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.detach(Task, script.Rebind) borrow [0, 1] { done() failed(Fault) fault }
request task.release(Task) take [0] yields releases { done() }
request value.drop[Object](Object) take [0] yields releases { done() }
request task.wait_signal.Node.renamed(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request engine.call.Object.notification(Object, int, bool) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed pre fitsInt(#1, -2147483648, 2147483647) else NarrowInt { ok() }
request engine.call.Node.is_inside_tree(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(bool) }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Rebind.var.n(Ctx, script.Rebind) -> (int) delta 1 { ok fault stop }
contract script.Rebind.class.attach(Ctx, script.Rebind) -> () ctx sync final { ok fault }
contract script.Rebind.read_after(Ctx, script.Rebind, Object, script.Rebind) -> (int) delta 1 { ok fault stop }
contract script.Rebind.extends.read_after(Ctx, script.Rebind, Object, script.Rebind) -> (int) ctx sync final { ok fault }
contract script.Rebind.write_after(Ctx, script.Rebind, Object, script.Rebind) -> () delta 1 { ok fault stop }
contract script.Rebind.extends.write_after(Ctx, script.Rebind, Object, script.Rebind) -> () ctx sync final { ok fault }
contract script.Rebind.one(Ctx, script.Rebind) -> (int) delta 1 { ok fault stop }
contract script.Rebind.call_after(Ctx, script.Rebind, Object, script.Rebind) -> (int) delta 1 { ok fault stop }
contract script.Rebind.extends.call_after(Ctx, script.Rebind, Object, script.Rebind) -> (int) ctx sync final { ok fault }
contract script.Rebind.mark(Ctx, script.Rebind) -> () ctx run final { ok fault stop }
contract script.Rebind.start_after(Ctx, script.Rebind, Object, script.Rebind) -> () delta 1 { ok fault stop }
contract script.Rebind.extends.start_after(Ctx, script.Rebind, Object, script.Rebind) -> () ctx sync final { ok fault }
contract script.Rebind.detach_after(Ctx, script.Rebind, Object, script.Rebind) -> () delta 1 { ok fault stop }
contract script.Rebind.extends.detach_after(Ctx, script.Rebind, Object, script.Rebind) -> () ctx sync final { ok fault }
contract script.Rebind.peek(Ctx, script.Rebind, Object) -> (int) delta 1 { ok fault stop }
contract script.Rebind.peek_other(Ctx, script.Rebind, Object, script.Rebind) -> (int) delta 1 { ok fault stop }
contract script.Rebind.extends.peek_other(Ctx, script.Rebind, Object, script.Rebind) -> (int) ctx sync final { ok fault }
contract script.Rebind.mate_after(Ctx, script.Rebind, Object) -> (int) delta 1 { ok fault stop }
contract script.Rebind.extends.mate_after(Ctx, script.Rebind, Object) -> (int) ctx sync final { ok fault }
contract script.Rebind.give_after(Ctx, script.Rebind, Object, script.Rebind) -> (script.Rebind) delta 1 { ok fault stop }
contract script.Rebind.extends.give_after(Ctx, script.Rebind, Object, script.Rebind) -> (script.Rebind) ctx sync final { ok fault }
contract script.Rebind.read_now(Ctx, script.Rebind, script.Rebind) -> (int) delta 1 { ok fault stop }
contract script.Rebind.extends.read_now(Ctx, script.Rebind, script.Rebind) -> (int) ctx sync final { ok fault }
contract script.Rebind.linger(Ctx, script.Rebind) -> () ctx run final { ok fault stop }
contract script.Rebind.start_linger(Ctx, script.Rebind, script.Rebind) -> () delta 1 { ok fault stop }
contract script.Rebind.extends.start_linger(Ctx, script.Rebind, script.Rebind) -> () ctx sync final { ok fault }
block script.Rebind.var.n halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.var.n go2 uses [ctx_0, self_1]
block script.Rebind.var.n chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Rebind.class.attach ok1 uses [ctx_0, self_1]
block script.Rebind.class.attach bad2 uses [ctx_0, self_1, z_3]
block script.Rebind.class.attach ok4 uses [ctx_0, self_1, z_3] facts [@rt.binding_live.script.Rebind(self_1)]
block script.Rebind.class.attach bad6 uses [ctx_0, self_1]
block script.Rebind.class.attach ok8 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Rebind.read_after ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.read_after halt2 uses [pinger_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.read_after rel3 uses [z_4, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.read_after got4 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.read_after halt5 uses [pinger_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.read_after rel6 uses [z_7, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.read_after rel7 uses [z_6]
block script.Rebind.read_after go8 uses [ctx_0, self_1, pinger_2, other_3, z_6]
block script.Rebind.read_after chk9 uses [ctx_0, self_1, pinger_2, other_3, z_6] facts [isRun(ctx_0)]
block script.Rebind.read_after bad10 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.read_after failed11 uses [pinger_2]
block script.Rebind.read_after rel12 uses [z_14]
block script.Rebind.read_after bad13 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.read_after failed14 uses [pinger_2]
block script.Rebind.read_after rel15 uses [z_17]
block script.Rebind.read_after ok16 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.binding_live.script.Rebind(other_3)]
block script.Rebind.read_after go17 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.read_after chk18 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Rebind.read_after bad19 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.read_after failed20 uses [pinger_2]
block script.Rebind.read_after rel21 uses [z_25]
block script.Rebind.read_after ok22 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.object_alive(pinger_2)]
block script.Rebind.extends.read_after ok1 uses [ctx_0, self_1, other_3]
block script.Rebind.extends.read_after bad3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.read_after failed4 uses [pinger_2]
block script.Rebind.extends.read_after ok5 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Rebind.write_after ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.write_after halt2 uses [pinger_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.write_after rel3 uses [z_4, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.write_after halt4 uses [pinger_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.write_after rel5 uses [z_6, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.write_after go7 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.write_after chk8 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Rebind.write_after bad9 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.write_after failed10 uses [pinger_2]
block script.Rebind.write_after rel11 uses [z_13]
block script.Rebind.write_after ok12 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.binding_live.script.Rebind(other_3)]
block script.Rebind.write_after go13 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.write_after chk14 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Rebind.write_after bad15 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.write_after failed16 uses [pinger_2]
block script.Rebind.write_after rel17 uses [z_21]
block script.Rebind.write_after ok18 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.object_alive(pinger_2)]
block script.Rebind.extends.write_after ok1 uses [ctx_0, self_1, other_3]
block script.Rebind.extends.write_after bad3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.write_after failed4 uses [pinger_2]
block script.Rebind.extends.write_after ok5 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Rebind.one halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.one go2 uses [ctx_0, self_1]
block script.Rebind.one chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Rebind.call_after ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after halt2 uses [pinger_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.call_after rel3 uses [z_4, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.call_after out4 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after got5 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after false6 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after failed7 uses [pinger_2]
block script.Rebind.call_after rel8 uses [z_8]
block script.Rebind.call_after true9 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after ok10 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after halt11 uses [pinger_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.call_after rel12 uses [z_11, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.call_after go13 uses [ctx_0, self_1, pinger_2, other_3, z_10]
block script.Rebind.call_after chk14 uses [ctx_0, self_1, pinger_2, other_3, z_10] facts [isRun(ctx_0)]
block script.Rebind.call_after fault15 uses [pinger_2]
block script.Rebind.call_after rel16 uses [z_18]
block script.Rebind.call_after stop17 uses [pinger_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.call_after rel18 uses [z_20, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.call_after bad19 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after failed20 uses [pinger_2]
block script.Rebind.call_after rel21 uses [z_22]
block script.Rebind.call_after ok22 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Rebind.call_after bad23 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after failed24 uses [pinger_2]
block script.Rebind.call_after rel25 uses [z_25]
block script.Rebind.call_after halt26 uses [pinger_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.call_after rel27 uses [z_28, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.call_after rel28 uses [r_27]
block script.Rebind.call_after go29 uses [ctx_0, self_1, pinger_2, other_3, r_27]
block script.Rebind.call_after chk30 uses [ctx_0, self_1, pinger_2, other_3, r_27] facts [isRun(ctx_0)]
block script.Rebind.call_after go31 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after chk32 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Rebind.call_after bad33 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after failed34 uses [pinger_2]
block script.Rebind.call_after rel35 uses [z_40]
block script.Rebind.call_after ok36 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.object_alive(pinger_2)]
block script.Rebind.extends.call_after ok1 uses [ctx_0, self_1, other_3]
block script.Rebind.extends.call_after bad3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.call_after failed4 uses [pinger_2]
block script.Rebind.extends.call_after ok5 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Rebind.mark halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.mark go2 uses [ctx_0, self_1]
block script.Rebind.mark chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Rebind.mark bad4 uses [ctx_0, self_1]
block script.Rebind.mark ok6 uses [ctx_0, self_1] facts [@rt.binding_live.script.Rebind(self_1)]
block script.Rebind.start_after ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.start_after halt2 uses [pinger_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_after rel3 uses [z_4, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_after started4 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.start_after halt5 uses [pinger_2, z_6, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_after rel6 uses [pinger_2, z_7, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_after rel7 uses [z_7, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_after done8 uses [ctx_0, self_1, pinger_2, other_3, t_9]
block script.Rebind.start_after halt9 uses [pinger_2, t_9, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_after rel10 uses [pinger_2, z_10, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_after rel11 uses [z_10, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_after halt12 uses [pinger_2, t_9, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_after rel13 uses [pinger_2, z_11, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_after rel14 uses [z_11, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_after rel15 uses [pinger_2]
block script.Rebind.start_after go17 uses [ctx_0, self_1, pinger_2, other_3, t_9]
block script.Rebind.start_after chk18 uses [ctx_0, self_1, pinger_2, other_3, t_9] facts [isRun(ctx_0)]
block script.Rebind.start_after go19 uses [ctx_0, self_1, pinger_2, other_3, t_9]
block script.Rebind.start_after chk20 uses [ctx_0, self_1, pinger_2, other_3, t_9] facts [isRun(ctx_0)]
block script.Rebind.start_after failed21 uses [pinger_2, t_9]
block script.Rebind.start_after rel22 uses [pinger_2, z_23]
block script.Rebind.start_after rel23 uses [z_23]
block script.Rebind.start_after go24 uses [ctx_0, self_1, pinger_2, other_3, z_6]
block script.Rebind.start_after chk25 uses [ctx_0, self_1, pinger_2, other_3, z_6] facts [isRun(ctx_0)]
block script.Rebind.start_after failed26 uses [pinger_2]
block script.Rebind.start_after rel27 uses [z_30]
block script.Rebind.start_after go28 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.start_after chk29 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Rebind.start_after bad30 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.start_after failed31 uses [pinger_2]
block script.Rebind.start_after rel32 uses [z_37]
block script.Rebind.start_after ok33 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.object_alive(pinger_2)]
block script.Rebind.extends.start_after ok1 uses [ctx_0, self_1, other_3]
block script.Rebind.extends.start_after bad3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.start_after failed4 uses [pinger_2]
block script.Rebind.extends.start_after ok5 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Rebind.detach_after started1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.detach_after halt2 uses [pinger_2, z_5, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after rel3 uses [pinger_2, z_6, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after rel4 uses [z_6, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after ok5 uses [ctx_0, self_1, pinger_2, other_3, t_8]
block script.Rebind.detach_after halt6 uses [pinger_2, t_8, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after rel7 uses [pinger_2, z_9, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after rel8 uses [z_9, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after done9 uses [ctx_0, self_1, pinger_2, other_3, t_8]
block script.Rebind.detach_after halt10 uses [pinger_2, t_8, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after rel11 uses [pinger_2, z_10, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after rel12 uses [z_10, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after halt13 uses [pinger_2, t_8, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after rel14 uses [pinger_2, z_11, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after rel15 uses [z_11, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after rel16 uses [pinger_2]
block script.Rebind.detach_after go18 uses [ctx_0, self_1, pinger_2, other_3, t_8]
block script.Rebind.detach_after chk19 uses [ctx_0, self_1, pinger_2, other_3, t_8] facts [isRun(ctx_0)]
block script.Rebind.detach_after go20 uses [ctx_0, self_1, pinger_2, other_3, t_8]
block script.Rebind.detach_after chk21 uses [ctx_0, self_1, pinger_2, other_3, t_8] facts [isRun(ctx_0)]
block script.Rebind.detach_after failed22 uses [pinger_2, t_8]
block script.Rebind.detach_after rel23 uses [pinger_2, z_23]
block script.Rebind.detach_after rel24 uses [z_23]
block script.Rebind.detach_after go25 uses [ctx_0, self_1, pinger_2, other_3, t_8]
block script.Rebind.detach_after chk26 uses [ctx_0, self_1, pinger_2, other_3, t_8] facts [isRun(ctx_0)]
block script.Rebind.detach_after bad27 uses [ctx_0, self_1, pinger_2, other_3, t_8]
block script.Rebind.detach_after failed28 uses [pinger_2, t_8]
block script.Rebind.detach_after rel29 uses [pinger_2, z_30]
block script.Rebind.detach_after rel30 uses [z_30]
block script.Rebind.detach_after ok31 uses [ctx_0, self_1, pinger_2, other_3, t_8] facts [@rt.object_alive(pinger_2)]
block script.Rebind.detach_after go32 uses [ctx_0, self_1, pinger_2, other_3, z_5]
block script.Rebind.detach_after chk33 uses [ctx_0, self_1, pinger_2, other_3, z_5] facts [isRun(ctx_0)]
block script.Rebind.detach_after failed34 uses [pinger_2]
block script.Rebind.detach_after rel35 uses [z_38]
block script.Rebind.extends.detach_after ok1 uses [ctx_0, self_1, other_3]
block script.Rebind.extends.detach_after bad3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.detach_after failed4 uses [pinger_2]
block script.Rebind.extends.detach_after ok5 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Rebind.peek ok1 uses [ctx_0, self_1, pinger_2]
block script.Rebind.peek halt2 uses [pinger_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.peek rel3 uses [z_3, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.peek ok4 uses [ctx_0, self_1, pinger_2]
block script.Rebind.peek halt5 uses [pinger_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.peek rel6 uses [z_7, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.peek got7 uses [ctx_0, self_1, pinger_2, z_6]
block script.Rebind.peek halt8 uses [pinger_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.peek rel9 uses [z_10, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.peek rel10 uses [z_9]
block script.Rebind.peek go11 uses [ctx_0, self_1, pinger_2, z_6, z_9]
block script.Rebind.peek chk12 uses [ctx_0, self_1, pinger_2, z_6, z_9] facts [isRun(ctx_0)]
block script.Rebind.peek bad13 uses [ctx_0, self_1, pinger_2, z_6]
block script.Rebind.peek failed14 uses [pinger_2]
block script.Rebind.peek rel15 uses [z_17]
block script.Rebind.peek bad16 uses [ctx_0, self_1, pinger_2, z_6]
block script.Rebind.peek failed17 uses [pinger_2]
block script.Rebind.peek rel18 uses [z_20]
block script.Rebind.peek ok19 uses [ctx_0, self_1, pinger_2, z_6] facts [@rt.binding_live.script.Rebind(self_1)]
block script.Rebind.peek go20 uses [ctx_0, self_1, pinger_2, z_6]
block script.Rebind.peek chk21 uses [ctx_0, self_1, pinger_2, z_6] facts [isRun(ctx_0)]
block script.Rebind.peek bad22 uses [ctx_0, self_1, pinger_2, t_4]
block script.Rebind.peek failed23 uses [pinger_2]
block script.Rebind.peek rel24 uses [z_28]
block script.Rebind.peek ok25 uses [ctx_0, self_1, pinger_2, t_4] facts [@rt.object_alive(t_4)]
block script.Rebind.peek go26 uses [ctx_0, self_1, pinger_2]
block script.Rebind.peek chk27 uses [ctx_0, self_1, pinger_2] facts [isRun(ctx_0)]
block script.Rebind.peek bad28 uses [ctx_0, self_1, pinger_2]
block script.Rebind.peek failed29 uses [pinger_2]
block script.Rebind.peek rel30 uses [z_36]
block script.Rebind.peek ok31 uses [ctx_0, self_1, pinger_2] facts [@rt.object_alive(pinger_2)]
block script.Rebind.peek_other out1 uses [ctx_0, self_1, other_3]
block script.Rebind.peek_other got2 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.peek_other false3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.peek_other failed4 uses [pinger_2]
block script.Rebind.peek_other rel5 uses [z_7]
block script.Rebind.peek_other true6 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.peek_other ok7 uses [ctx_0, self_1, other_3]
block script.Rebind.peek_other halt8 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.peek_other go9 uses [ctx_0, self_1, other_3, z_9]
block script.Rebind.peek_other chk10 uses [ctx_0, self_1, other_3, z_9] facts [isRun(ctx_0)]
block script.Rebind.peek_other stop12 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.peek_other bad13 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.peek_other failed14 uses [pinger_2]
block script.Rebind.peek_other rel15 uses [z_21]
block script.Rebind.peek_other ok16 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Rebind.peek_other bad17 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.peek_other failed18 uses [pinger_2]
block script.Rebind.peek_other rel19 uses [z_24]
block script.Rebind.peek_other halt20 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.peek_other go21 uses [ctx_0, self_1, other_3, r_26]
block script.Rebind.peek_other chk22 uses [ctx_0, self_1, other_3, r_26] facts [isRun(ctx_0)]
block script.Rebind.extends.peek_other ok1 uses [ctx_0, self_1, other_3]
block script.Rebind.extends.peek_other bad3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.peek_other failed4 uses [pinger_2]
block script.Rebind.extends.peek_other ok5 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Rebind.mate_after ok1 uses [ctx_0, self_1, pinger_2]
block script.Rebind.mate_after halt2 uses [pinger_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.mate_after rel3 uses [z_3, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.mate_after got4 uses [ctx_0, self_1, pinger_2]
block script.Rebind.mate_after got5 uses [ctx_0, self_1, pinger_2, z_5]
block script.Rebind.mate_after halt6 uses [pinger_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.mate_after rel7 uses [z_8, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.mate_after rel8 uses [z_7]
block script.Rebind.mate_after go9 uses [ctx_0, self_1, pinger_2, z_7]
block script.Rebind.mate_after chk10 uses [ctx_0, self_1, pinger_2, z_7] facts [isRun(ctx_0)]
block script.Rebind.mate_after bad11 uses [ctx_0, self_1, pinger_2, z_5]
block script.Rebind.mate_after failed12 uses [pinger_2]
block script.Rebind.mate_after rel13 uses [z_15]
block script.Rebind.mate_after bad14 uses [ctx_0, self_1, pinger_2, z_5]
block script.Rebind.mate_after failed15 uses [pinger_2]
block script.Rebind.mate_after rel16 uses [z_18]
block script.Rebind.mate_after ok17 uses [ctx_0, self_1, pinger_2, z_5] facts [@rt.binding_live.script.Rebind(z_5)]
block script.Rebind.mate_after bad18 uses [ctx_0, self_1, pinger_2]
block script.Rebind.mate_after failed19 uses [pinger_2]
block script.Rebind.mate_after rel20 uses [z_21]
block script.Rebind.mate_after bad21 uses [ctx_0, self_1, pinger_2]
block script.Rebind.mate_after failed22 uses [pinger_2]
block script.Rebind.mate_after rel23 uses [z_24]
block script.Rebind.mate_after ok24 uses [ctx_0, self_1, pinger_2] facts [@rt.binding_live.script.Rebind(self_1)]
block script.Rebind.mate_after go25 uses [ctx_0, self_1, pinger_2]
block script.Rebind.mate_after chk26 uses [ctx_0, self_1, pinger_2] facts [isRun(ctx_0)]
block script.Rebind.mate_after bad27 uses [ctx_0, self_1, pinger_2]
block script.Rebind.mate_after failed28 uses [pinger_2]
block script.Rebind.mate_after rel29 uses [z_32]
block script.Rebind.mate_after ok30 uses [ctx_0, self_1, pinger_2] facts [@rt.object_alive(pinger_2)]
block script.Rebind.extends.mate_after ok1 uses [ctx_0, self_1]
block script.Rebind.extends.mate_after bad3 uses [ctx_0, self_1, pinger_2]
block script.Rebind.extends.mate_after failed4 uses [pinger_2]
block script.Rebind.extends.mate_after ok5 uses [ctx_0, self_1, pinger_2] facts [depthOk(@rt.depth())]
block script.Rebind.give_after ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.give_after halt2 uses [pinger_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.give_after rel3 uses [z_4, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.give_after halt4 uses [pinger_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.give_after rel5 uses [z_5, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.give_after rel6 uses [other_3]
block script.Rebind.give_after go7 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.give_after chk8 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Rebind.give_after go9 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.give_after chk10 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Rebind.give_after bad11 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.give_after failed12 uses [pinger_2]
block script.Rebind.give_after rel13 uses [z_17]
block script.Rebind.give_after ok14 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.object_alive(pinger_2)]
block script.Rebind.extends.give_after ok1 uses [ctx_0, self_1, other_3]
block script.Rebind.extends.give_after bad3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.give_after failed4 uses [pinger_2]
block script.Rebind.extends.give_after ok5 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Rebind.read_now got1 uses [ctx_0, self_1, other_2]
block script.Rebind.read_now halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.read_now go3 uses [ctx_0, self_1, other_2, z_4]
block script.Rebind.read_now chk4 uses [ctx_0, self_1, other_2, z_4] facts [isRun(ctx_0)]
block script.Rebind.read_now bad5 uses [ctx_0, self_1, other_2]
block script.Rebind.read_now bad7 uses [ctx_0, self_1, other_2]
block script.Rebind.read_now ok9 uses [ctx_0, self_1, other_2] facts [@rt.binding_live.script.Rebind(other_2)]
block script.Rebind.extends.read_now ok1 uses [ctx_0, self_1, other_2]
block script.Rebind.extends.read_now bad3 uses [ctx_0, self_1, other_2]
block script.Rebind.extends.read_now ok5 uses [ctx_0, self_1, other_2] facts [depthOk(@rt.depth())]
block script.Rebind.linger waiting1 uses [ctx_0, self_1, t_2]
block script.Rebind.linger halt2 uses [t_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.linger woke3 uses [ctx_0, self_1, t_2]
block script.Rebind.linger halt4 uses [t_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.linger halt5 uses [t_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.linger go6 uses [ctx_0, self_1, t_2]
block script.Rebind.linger chk7 uses [ctx_0, self_1, t_2] facts [isRun(ctx_0)]
block script.Rebind.linger bad8 uses [ctx_0, self_1, t_2]
block script.Rebind.linger failed9 uses [t_2]
block script.Rebind.linger ok10 uses [ctx_0, self_1, t_2] facts [@rt.binding_live.script.Rebind(self_1)]
block script.Rebind.linger go11 uses [ctx_0, self_1, t_2, z_6]
block script.Rebind.linger chk12 uses [ctx_0, self_1, t_2, z_6] facts [isRun(ctx_0)]
block script.Rebind.linger stopped13 uses [t_2]
block script.Rebind.linger deep14 uses [ctx_0, self_1, t_2, z_4]
block script.Rebind.linger failed15 uses [t_2]
block script.Rebind.linger halt16 uses [t_2, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.linger go17 uses [ctx_0, self_1, t_2, z_4]
block script.Rebind.linger chk18 uses [ctx_0, self_1, t_2, z_4] facts [isRun(ctx_0)]
block script.Rebind.linger go19 uses [ctx_0, self_1, t_2, z_4]
block script.Rebind.linger chk20 uses [ctx_0, self_1, t_2, z_4] facts [isRun(ctx_0)]
block script.Rebind.linger failed21 uses [t_2]
block script.Rebind.linger bad22 uses [ctx_0, self_1, t_2]
block script.Rebind.linger failed23 uses [t_2]
block script.Rebind.linger ok24 uses [ctx_0, self_1, t_2] facts [@rt.object_alive(t_2)]
block script.Rebind.start_linger started1 uses [ctx_0, self_1, other_2]
block script.Rebind.start_linger halt2 uses [z_4, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_linger rel3 uses [z_5, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_linger done4 uses [ctx_0, self_1, other_2, t_7]
block script.Rebind.start_linger halt5 uses [t_7, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_linger rel6 uses [z_8, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_linger halt7 uses [t_7, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_linger rel8 uses [z_9, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_linger go10 uses [ctx_0, self_1, other_2, t_7]
block script.Rebind.start_linger chk11 uses [ctx_0, self_1, other_2, t_7] facts [isRun(ctx_0)]
block script.Rebind.start_linger go12 uses [ctx_0, self_1, other_2, t_7]
block script.Rebind.start_linger chk13 uses [ctx_0, self_1, other_2, t_7] facts [isRun(ctx_0)]
block script.Rebind.start_linger failed14 uses [t_7]
block script.Rebind.start_linger rel15 uses [z_21]
block script.Rebind.start_linger go16 uses [ctx_0, self_1, other_2, z_4]
block script.Rebind.start_linger chk17 uses [ctx_0, self_1, other_2, z_4] facts [isRun(ctx_0)]
block script.Rebind.extends.start_linger ok1 uses [ctx_0, self_1, other_2]
block script.Rebind.extends.start_linger bad3 uses [ctx_0, self_1, other_2]
block script.Rebind.extends.start_linger ok5 uses [ctx_0, self_1, other_2] facts [depthOk(@rt.depth())]

script.Rebind.var.n(Ctx, script.Rebind) -> (int) {
start0(ctx_0: Ctx, self_1: script.Rebind):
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

script.Rebind.class.attach(Ctx, script.Rebind) -> () {
start0(ctx_0: Ctx, self_1: script.Rebind):
    ok_12: bool = check depthOk(@rt.depth())
    case ok_12 {
        false() -> bad6()
        true() -> ok8()
    }
ok1(z_3: int):
    ok_7: bool = check @rt.binding_live.script.Rebind(self_1)
    case ok_7 {
        false() -> bad2()
        true() -> ok4()
    }
bad2():
    ask rt.fail.BindingTerminated(class#decl_1) @class#decl_1 {
        failed(y_5) -> failed3(y_5)
    }
failed3(z_6: Fault):
    end fault(z_6)
ok4():
    old_4: Empty+int = swap member.script.Rebind.n(self_1, Full(z_3))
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
    call script.Rebind.var.n(ctx_0, self_1) @class#decl_1 {
        ok(y_2) -> ok1(y_2)
        fault(y_8) -> fault5(y_8)
    }
}

script.Rebind.read_after(Ctx, script.Rebind, Object, script.Rebind) -> (int) {
start0(ctx_0: Ctx, self_1: script.Rebind, pinger_2: Object, other_3: script.Rebind):
    ok_26: bool = check @rt.object_alive(pinger_2)
    case ok_26 {
        false() -> bad19()
        true() -> ok22()
    }
ok1():
    case ctx_0 {
        sync(i_22) -> go17()
        run(t_23) -> chk18(t_23)
    }
halt2(z_4: Reason):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel3()
    }
rel3():
    end stop(z_4)
got4(z_6: int):
    case ctx_0 {
        sync(i_11) -> go8()
        run(t_12) -> chk9(t_12)
    }
halt5(z_7: Reason):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel6()
    }
rel6():
    end stop(z_7)
rel7():
    end ok(z_6)
go8():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel7()
    }
chk9(z_8: &Task):
    plan_9: Empty+Reason = load rt.task_plan(z_8)
    case plan_9 {
        Empty() -> go8()
        Full(r_10) -> halt5(r_10)
    }
bad10():
    ask rt.fail.SlotEmpty(read_after#func_2) @read_after#func_2 {
        failed(y_13) -> failed11(y_13)
    }
failed11(z_14: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel12()
    }
rel12():
    end fault(z_14)
bad13():
    ask rt.fail.BindingTerminated(read_after#func_2) @read_after#func_2 {
        failed(y_16) -> failed14(y_16)
    }
failed14(z_17: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel15()
    }
rel15():
    end fault(z_17)
ok16():
    t_5: Empty+int = load member.script.Rebind.n(other_3)
    case t_5 {
        Empty() -> bad10()
        Full(o_15) -> got4(o_15)
    }
go17():
    ok_18: bool = check @rt.binding_live.script.Rebind(other_3)
    case ok_18 {
        false() -> bad13()
        true() -> ok16()
    }
chk18(z_19: &Task):
    plan_20: Empty+Reason = load rt.task_plan(z_19)
    case plan_20 {
        Empty() -> go17()
        Full(r_21) -> halt2(r_21)
    }
bad19():
    ask rt.fail.ObjectFreed(read_after#func_1) @read_after#func_1 {
        failed(y_24) -> failed20(y_24)
    }
failed20(z_25: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel21()
    }
rel21():
    end fault(z_25)
ok22():
    ask engine.call.Object.notification(pinger_2, 77, false) @read_after#func_1 {
        ok() -> ok1()
    }
}

script.Rebind.extends.read_after(Ctx, script.Rebind, Object, script.Rebind) -> (int) {
start0(ctx_0: Ctx, self_1: script.Rebind, pinger_2: Object, other_3: script.Rebind):
    ok_10: bool = check depthOk(@rt.depth())
    case ok_10 {
        false() -> bad3()
        true() -> ok5()
    }
ok1(z_5: int):
    end ok(z_5)
fault2(z_7: Fault):
    end fault(z_7)
bad3():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_8) -> failed4(y_8)
    }
failed4(z_9: Fault):
    end fault(z_9) hand(pinger_2)
ok5():
    call script.Rebind.read_after(ctx_0, self_1, pinger_2, other_3) @ℓ {
        ok(y_4) -> ok1(y_4)
        fault(y_6) -> fault2(y_6)
    }
}

script.Rebind.write_after(Ctx, script.Rebind, Object, script.Rebind) -> () {
start0(ctx_0: Ctx, self_1: script.Rebind, pinger_2: Object, other_3: script.Rebind):
    ok_22: bool = check @rt.object_alive(pinger_2)
    case ok_22 {
        false() -> bad15()
        true() -> ok18()
    }
ok1():
    case ctx_0 {
        sync(i_18) -> go13()
        run(t_19) -> chk14(t_19)
    }
halt2(z_4: Reason):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel3()
    }
rel3():
    end stop(z_4)
halt4(z_6: Reason):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel5()
    }
rel5():
    end stop(z_6)
rel6():
    end ok()
go7():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel6()
    }
chk8(z_7: &Task):
    plan_8: Empty+Reason = load rt.task_plan(z_7)
    case plan_8 {
        Empty() -> go7()
        Full(r_9) -> halt4(r_9)
    }
bad9():
    ask rt.fail.BindingTerminated(write_after#func_2) @write_after#func_2 {
        failed(y_12) -> failed10(y_12)
    }
failed10(z_13: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel11()
    }
rel11():
    end fault(z_13)
ok12():
    old_5: Empty+int = swap member.script.Rebind.n(other_3, Full(42))
    case ctx_0 {
        sync(i_10) -> go7()
        run(t_11) -> chk8(t_11)
    }
go13():
    ok_14: bool = check @rt.binding_live.script.Rebind(other_3)
    case ok_14 {
        false() -> bad9()
        true() -> ok12()
    }
chk14(z_15: &Task):
    plan_16: Empty+Reason = load rt.task_plan(z_15)
    case plan_16 {
        Empty() -> go13()
        Full(r_17) -> halt2(r_17)
    }
bad15():
    ask rt.fail.ObjectFreed(write_after#func_1) @write_after#func_1 {
        failed(y_20) -> failed16(y_20)
    }
failed16(z_21: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel17()
    }
rel17():
    end fault(z_21)
ok18():
    ask engine.call.Object.notification(pinger_2, 77, false) @write_after#func_1 {
        ok() -> ok1()
    }
}

script.Rebind.extends.write_after(Ctx, script.Rebind, Object, script.Rebind) -> () {
start0(ctx_0: Ctx, self_1: script.Rebind, pinger_2: Object, other_3: script.Rebind):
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
    call script.Rebind.write_after(ctx_0, self_1, pinger_2, other_3) @ℓ {
        ok() -> ok1()
        fault(y_4) -> fault2(y_4)
    }
}

script.Rebind.one(Ctx, script.Rebind) -> (int) {
start0(ctx_0: Ctx, self_1: script.Rebind):
    case ctx_0 {
        sync(i_6) -> go2()
        run(t_7) -> chk3(t_7)
    }
halt1(z_2: Reason):
    end stop(z_2)
go2():
    end ok(1)
chk3(z_3: &Task):
    plan_4: Empty+Reason = load rt.task_plan(z_3)
    case plan_4 {
        Empty() -> go2()
        Full(r_5) -> halt1(r_5)
    }
}

script.Rebind.call_after(Ctx, script.Rebind, Object, script.Rebind) -> (int) {
start0(ctx_0: Ctx, self_1: script.Rebind, pinger_2: Object, other_3: script.Rebind):
    ok_41: bool = check @rt.object_alive(pinger_2)
    case ok_41 {
        false() -> bad33()
        true() -> ok36()
    }
ok1():
    case ctx_0 {
        sync(i_37) -> go31()
        run(t_38) -> chk32(t_38)
    }
halt2(z_4: Reason):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel3()
    }
rel3():
    end stop(z_4)
out4(r_27: int):
    case ctx_0 {
        sync(i_32) -> go29()
        run(t_33) -> chk30(t_33)
    }
got5(z_6: bool):
    case z_6 {
        false() -> false6()
        true() -> true9()
    }
false6():
    ask rt.fail.BindingTerminated(call_after#func_2) @call_after#func_2 {
        failed(y_7) -> failed7(y_7)
    }
failed7(z_8: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel8()
    }
rel8():
    end fault(z_8)
true9():
    ok_23: bool = check depthOk(@rt.depth())
    case ok_23 {
        false() -> bad19()
        true() -> ok22()
    }
ok10(z_10: int):
    case ctx_0 {
        sync(i_15) -> go13()
        run(t_16) -> chk14(t_16)
    }
halt11(z_11: Reason):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel12()
    }
rel12():
    end stop(z_11)
go13():
    jump out4(z_10)
chk14(z_12: &Task):
    plan_13: Empty+Reason = load rt.task_plan(z_12)
    case plan_13 {
        Empty() -> go13()
        Full(r_14) -> halt11(r_14)
    }
fault15(z_18: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel16()
    }
rel16():
    end fault(z_18)
stop17(z_20: Reason):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel18()
    }
rel18():
    end stop(z_20)
bad19():
    ask rt.fail.CallDepth(call_after#func_2) @call_after#func_2 {
        failed(y_21) -> failed20(y_21)
    }
failed20(z_22: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel21()
    }
rel21():
    end fault(z_22)
ok22():
    call script.Rebind.one(ctx_0, other_3) @call_after#func_2 {
        ok(y_9) -> ok10(y_9)
        fault(y_17) -> fault15(y_17)
        stop(y_19) -> stop17(y_19)
    }
bad23():
    ask rt.fail.BindingTerminated(call_after#func_2) @call_after#func_2 {
        failed(y_24) -> failed24(y_24)
    }
failed24(z_25: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel25()
    }
rel25():
    end fault(z_25)
halt26(z_28: Reason):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel27()
    }
rel27():
    end stop(z_28)
rel28():
    end ok(r_27)
go29():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel28()
    }
chk30(z_29: &Task):
    plan_30: Empty+Reason = load rt.task_plan(z_29)
    case plan_30 {
        Empty() -> go29()
        Full(r_31) -> halt26(r_31)
    }
go31():
    t_5: Empty+bool = load rt.binding_live.script.Rebind(other_3)
    case t_5 {
        Empty() -> bad23()
        Full(o_26) -> got5(o_26)
    }
chk32(z_34: &Task):
    plan_35: Empty+Reason = load rt.task_plan(z_34)
    case plan_35 {
        Empty() -> go31()
        Full(r_36) -> halt2(r_36)
    }
bad33():
    ask rt.fail.ObjectFreed(call_after#func_1) @call_after#func_1 {
        failed(y_39) -> failed34(y_39)
    }
failed34(z_40: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel35()
    }
rel35():
    end fault(z_40)
ok36():
    ask engine.call.Object.notification(pinger_2, 77, false) @call_after#func_1 {
        ok() -> ok1()
    }
}

script.Rebind.extends.call_after(Ctx, script.Rebind, Object, script.Rebind) -> (int) {
start0(ctx_0: Ctx, self_1: script.Rebind, pinger_2: Object, other_3: script.Rebind):
    ok_10: bool = check depthOk(@rt.depth())
    case ok_10 {
        false() -> bad3()
        true() -> ok5()
    }
ok1(z_5: int):
    end ok(z_5)
fault2(z_7: Fault):
    end fault(z_7)
bad3():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_8) -> failed4(y_8)
    }
failed4(z_9: Fault):
    end fault(z_9) hand(pinger_2)
ok5():
    call script.Rebind.call_after(ctx_0, self_1, pinger_2, other_3) @ℓ {
        ok(y_4) -> ok1(y_4)
        fault(y_6) -> fault2(y_6)
    }
}

script.Rebind.mark(Ctx, script.Rebind) -> () {
start0(ctx_0: Ctx, self_1: script.Rebind):
    ok_11: bool = check @rt.binding_live.script.Rebind(self_1)
    case ok_11 {
        false() -> bad4()
        true() -> ok6()
    }
halt1(z_3: Reason):
    end stop(z_3)
go2():
    end ok()
chk3(z_4: &Task):
    plan_5: Empty+Reason = load rt.task_plan(z_4)
    case plan_5 {
        Empty() -> go2()
        Full(r_6) -> halt1(r_6)
    }
bad4():
    ask rt.fail.BindingTerminated(mark#func_1) @mark#func_1 {
        failed(y_9) -> failed5(y_9)
    }
failed5(z_10: Fault):
    end fault(z_10)
ok6():
    old_2: Empty+int = swap member.script.Rebind.n(self_1, Full(99))
    case ctx_0 {
        sync(i_7) -> go2()
        run(t_8) -> chk3(t_8)
    }
}

script.Rebind.start_after(Ctx, script.Rebind, Object, script.Rebind) -> () {
start0(ctx_0: Ctx, self_1: script.Rebind, pinger_2: Object, other_3: script.Rebind):
    ok_38: bool = check @rt.object_alive(pinger_2)
    case ok_38 {
        false() -> bad30()
        true() -> ok33()
    }
ok1():
    case ctx_0 {
        sync(i_34) -> go28()
        run(t_35) -> chk29(t_35)
    }
halt2(z_4: Reason):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel3()
    }
rel3():
    end stop(z_4)
started4(z_6: Task[()]):
    case ctx_0 {
        sync(i_27) -> go24()
        run(t_28) -> chk25(t_28)
    }
halt5(z_7: Reason):
    o_8: Task = pure view(z_6)
    ask task.release(o_8) @ℓ {
        done() -> rel6()
    }
rel6():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel7()
    }
rel7():
    end stop(z_7)
done8():
    case ctx_0 {
        sync(i_20) -> go19()
        run(t_21) -> chk20(t_21)
    }
halt9(z_10: Reason):
    ask task.release(t_9) @ℓ {
        done() -> rel10()
    }
rel10():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel11()
    }
rel11():
    end stop(z_10)
halt12(z_11: Reason):
    ask task.release(t_9) @ℓ {
        done() -> rel13()
    }
rel13():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel14()
    }
rel14():
    end stop(z_11)
rel15():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel16()
    }
rel16():
    end ok()
go17():
    ask task.release(t_9) @ℓ {
        done() -> rel15()
    }
chk18(z_12: &Task):
    plan_13: Empty+Reason = load rt.task_plan(z_12)
    case plan_13 {
        Empty() -> go17()
        Full(r_14) -> halt12(r_14)
    }
go19():
    case ctx_0 {
        sync(i_15) -> go17()
        run(t_16) -> chk18(t_16)
    }
chk20(z_17: &Task):
    plan_18: Empty+Reason = load rt.task_plan(z_17)
    case plan_18 {
        Empty() -> go19()
        Full(r_19) -> halt9(r_19)
    }
failed21(z_23: Fault):
    ask task.release(t_9) @ℓ {
        done() -> rel22()
    }
rel22():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel23()
    }
rel23():
    end fault(z_23)
go24():
    t_9: Task = pure view(z_6)
    ask task.detach(t_9, self_1) @start_after#func_4 {
        done() -> done8()
        failed(y_22) -> failed21(y_22)
    }
chk25(z_24: &Task):
    plan_25: Empty+Reason = load rt.task_plan(z_24)
    case plan_25 {
        Empty() -> go24()
        Full(r_26) -> halt5(r_26)
    }
failed26(z_30: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel27()
    }
rel27():
    end fault(z_30)
go28():
    ask task.start.script.Rebind.mark(ctx_0, other_3) @start_after#func_2 {
        started(y_5) -> started4(y_5)
        failed(y_29) -> failed26(y_29)
    }
chk29(z_31: &Task):
    plan_32: Empty+Reason = load rt.task_plan(z_31)
    case plan_32 {
        Empty() -> go28()
        Full(r_33) -> halt2(r_33)
    }
bad30():
    ask rt.fail.ObjectFreed(start_after#func_1) @start_after#func_1 {
        failed(y_36) -> failed31(y_36)
    }
failed31(z_37: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel32()
    }
rel32():
    end fault(z_37)
ok33():
    ask engine.call.Object.notification(pinger_2, 77, false) @start_after#func_1 {
        ok() -> ok1()
    }
}

script.Rebind.extends.start_after(Ctx, script.Rebind, Object, script.Rebind) -> () {
start0(ctx_0: Ctx, self_1: script.Rebind, pinger_2: Object, other_3: script.Rebind):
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
    call script.Rebind.start_after(ctx_0, self_1, pinger_2, other_3) @ℓ {
        ok() -> ok1()
        fault(y_4) -> fault2(y_4)
    }
}

script.Rebind.detach_after(Ctx, script.Rebind, Object, script.Rebind) -> () {
start0(ctx_0: Ctx, self_1: script.Rebind, pinger_2: Object, other_3: script.Rebind):
    ask task.start.script.Rebind.mark(ctx_0, self_1) @detach_after#func_1 {
        started(y_4) -> started1(y_4)
        failed(y_37) -> failed34(y_37)
    }
started1(z_5: Task[()]):
    case ctx_0 {
        sync(i_35) -> go32()
        run(t_36) -> chk33(t_36)
    }
halt2(z_6: Reason):
    o_7: Task = pure view(z_5)
    ask task.release(o_7) @ℓ {
        done() -> rel3()
    }
rel3():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel4()
    }
rel4():
    end stop(z_6)
ok5():
    case ctx_0 {
        sync(i_27) -> go25()
        run(t_28) -> chk26(t_28)
    }
halt6(z_9: Reason):
    ask task.release(t_8) @ℓ {
        done() -> rel7()
    }
rel7():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel8()
    }
rel8():
    end stop(z_9)
done9():
    case ctx_0 {
        sync(i_20) -> go20()
        run(t_21) -> chk21(t_21)
    }
halt10(z_10: Reason):
    ask task.release(t_8) @ℓ {
        done() -> rel11()
    }
rel11():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel12()
    }
rel12():
    end stop(z_10)
halt13(z_11: Reason):
    ask task.release(t_8) @ℓ {
        done() -> rel14()
    }
rel14():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel15()
    }
rel15():
    end stop(z_11)
rel16():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel17()
    }
rel17():
    end ok()
go18():
    ask task.release(t_8) @ℓ {
        done() -> rel16()
    }
chk19(z_12: &Task):
    plan_13: Empty+Reason = load rt.task_plan(z_12)
    case plan_13 {
        Empty() -> go18()
        Full(r_14) -> halt13(r_14)
    }
go20():
    case ctx_0 {
        sync(i_15) -> go18()
        run(t_16) -> chk19(t_16)
    }
chk21(z_17: &Task):
    plan_18: Empty+Reason = load rt.task_plan(z_17)
    case plan_18 {
        Empty() -> go20()
        Full(r_19) -> halt10(r_19)
    }
failed22(z_23: Fault):
    ask task.release(t_8) @ℓ {
        done() -> rel23()
    }
rel23():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel24()
    }
rel24():
    end fault(z_23)
go25():
    ask task.detach(t_8, other_3) @detach_after#func_4 {
        done() -> done9()
        failed(y_22) -> failed22(y_22)
    }
chk26(z_24: &Task):
    plan_25: Empty+Reason = load rt.task_plan(z_24)
    case plan_25 {
        Empty() -> go25()
        Full(r_26) -> halt6(r_26)
    }
bad27():
    ask rt.fail.ObjectFreed(detach_after#func_3) @detach_after#func_3 {
        failed(y_29) -> failed28(y_29)
    }
failed28(z_30: Fault):
    ask task.release(t_8) @ℓ {
        done() -> rel29()
    }
rel29():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel30()
    }
rel30():
    end fault(z_30)
ok31():
    ask engine.call.Object.notification(pinger_2, 77, false) @detach_after#func_3 {
        ok() -> ok5()
    }
go32():
    t_8: Task = pure view(z_5)
    ok_31: bool = check @rt.object_alive(pinger_2)
    case ok_31 {
        false() -> bad27()
        true() -> ok31()
    }
chk33(z_32: &Task):
    plan_33: Empty+Reason = load rt.task_plan(z_32)
    case plan_33 {
        Empty() -> go32()
        Full(r_34) -> halt2(r_34)
    }
failed34(z_38: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel35()
    }
rel35():
    end fault(z_38)
}

script.Rebind.extends.detach_after(Ctx, script.Rebind, Object, script.Rebind) -> () {
start0(ctx_0: Ctx, self_1: script.Rebind, pinger_2: Object, other_3: script.Rebind):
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
    call script.Rebind.detach_after(ctx_0, self_1, pinger_2, other_3) @ℓ {
        ok() -> ok1()
        fault(y_4) -> fault2(y_4)
    }
}

script.Rebind.peek(Ctx, script.Rebind, Object) -> (int) {
start0(ctx_0: Ctx, self_1: script.Rebind, pinger_2: Object):
    ok_37: bool = check @rt.object_alive(pinger_2)
    case ok_37 {
        false() -> bad28()
        true() -> ok31()
    }
ok1():
    case ctx_0 {
        sync(i_33) -> go26()
        run(t_34) -> chk27(t_34)
    }
halt2(z_3: Reason):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel3()
    }
rel3():
    end stop(z_3)
ok4(z_6: bool):
    case ctx_0 {
        sync(i_25) -> go20()
        run(t_26) -> chk21(t_26)
    }
halt5(z_7: Reason):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel6()
    }
rel6():
    end stop(z_7)
got7(z_9: int):
    case ctx_0 {
        sync(i_14) -> go11()
        run(t_15) -> chk12(t_15)
    }
halt8(z_10: Reason):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel9()
    }
rel9():
    end stop(z_10)
rel10():
    end ok(z_9)
go11():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel10()
    }
chk12(z_11: &Task):
    plan_12: Empty+Reason = load rt.task_plan(z_11)
    case plan_12 {
        Empty() -> go11()
        Full(r_13) -> halt8(r_13)
    }
bad13():
    ask rt.fail.SlotEmpty(peek#func_4) @peek#func_4 {
        failed(y_16) -> failed14(y_16)
    }
failed14(z_17: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel15()
    }
rel15():
    end fault(z_17)
bad16():
    ask rt.fail.BindingTerminated(peek#func_4) @peek#func_4 {
        failed(y_19) -> failed17(y_19)
    }
failed17(z_20: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel18()
    }
rel18():
    end fault(z_20)
ok19():
    t_8: Empty+int = load member.script.Rebind.n(self_1)
    case t_8 {
        Empty() -> bad13()
        Full(o_18) -> got7(o_18)
    }
go20():
    ok_21: bool = check @rt.binding_live.script.Rebind(self_1)
    case ok_21 {
        false() -> bad16()
        true() -> ok19()
    }
chk21(z_22: &Task):
    plan_23: Empty+Reason = load rt.task_plan(z_22)
    case plan_23 {
        Empty() -> go20()
        Full(r_24) -> halt5(r_24)
    }
bad22():
    ask rt.fail.ObjectFreed(peek#func_3) @peek#func_3 {
        failed(y_27) -> failed23(y_27)
    }
failed23(z_28: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel24()
    }
rel24():
    end fault(z_28)
ok25():
    ask engine.call.Node.is_inside_tree(t_4) @peek#func_3 {
        ok(y_5) -> ok4(y_5)
    }
go26():
    t_4: Node = pure view(self_1)
    ok_29: bool = check @rt.object_alive(t_4)
    case ok_29 {
        false() -> bad22()
        true() -> ok25()
    }
chk27(z_30: &Task):
    plan_31: Empty+Reason = load rt.task_plan(z_30)
    case plan_31 {
        Empty() -> go26()
        Full(r_32) -> halt2(r_32)
    }
bad28():
    ask rt.fail.ObjectFreed(peek#func_1) @peek#func_1 {
        failed(y_35) -> failed29(y_35)
    }
failed29(z_36: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel30()
    }
rel30():
    end fault(z_36)
ok31():
    ask engine.call.Object.notification(pinger_2, 77, false) @peek#func_1 {
        ok() -> ok1()
    }
}

script.Rebind.peek_other(Ctx, script.Rebind, Object, script.Rebind) -> (int) {
start0(ctx_0: Ctx, self_1: script.Rebind, pinger_2: Object, other_3: script.Rebind):
    t_4: Empty+bool = load rt.binding_live.script.Rebind(other_3)
    case t_4 {
        Empty() -> bad17()
        Full(o_25) -> got2(o_25)
    }
out1(r_26: int):
    case ctx_0 {
        sync(i_31) -> go21()
        run(t_32) -> chk22(t_32)
    }
got2(z_5: bool):
    case z_5 {
        false() -> false3()
        true() -> true6()
    }
false3():
    ask rt.fail.BindingTerminated(peek_other#func_1) @peek_other#func_1 {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel5()
    }
rel5():
    end fault(z_7)
true6():
    ok_22: bool = check depthOk(@rt.depth())
    case ok_22 {
        false() -> bad13()
        true() -> ok16()
    }
ok7(z_9: int):
    case ctx_0 {
        sync(i_14) -> go9()
        run(t_15) -> chk10(t_15)
    }
halt8(z_10: Reason):
    end stop(z_10)
go9():
    jump out1(z_9)
chk10(z_11: &Task):
    plan_12: Empty+Reason = load rt.task_plan(z_11)
    case plan_12 {
        Empty() -> go9()
        Full(r_13) -> halt8(r_13)
    }
fault11(z_17: Fault):
    end fault(z_17)
stop12(z_19: Reason):
    end stop(z_19)
bad13():
    ask rt.fail.CallDepth(peek_other#func_1) @peek_other#func_1 {
        failed(y_20) -> failed14(y_20)
    }
failed14(z_21: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel15()
    }
rel15():
    end fault(z_21)
ok16():
    call script.Rebind.peek(ctx_0, other_3, pinger_2) @peek_other#func_1 {
        ok(y_8) -> ok7(y_8)
        fault(y_16) -> fault11(y_16)
        stop(y_18) -> stop12(y_18)
    }
bad17():
    ask rt.fail.BindingTerminated(peek_other#func_1) @peek_other#func_1 {
        failed(y_23) -> failed18(y_23)
    }
failed18(z_24: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel19()
    }
rel19():
    end fault(z_24)
halt20(z_27: Reason):
    end stop(z_27)
go21():
    end ok(r_26)
chk22(z_28: &Task):
    plan_29: Empty+Reason = load rt.task_plan(z_28)
    case plan_29 {
        Empty() -> go21()
        Full(r_30) -> halt20(r_30)
    }
}

script.Rebind.extends.peek_other(Ctx, script.Rebind, Object, script.Rebind) -> (int) {
start0(ctx_0: Ctx, self_1: script.Rebind, pinger_2: Object, other_3: script.Rebind):
    ok_10: bool = check depthOk(@rt.depth())
    case ok_10 {
        false() -> bad3()
        true() -> ok5()
    }
ok1(z_5: int):
    end ok(z_5)
fault2(z_7: Fault):
    end fault(z_7)
bad3():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_8) -> failed4(y_8)
    }
failed4(z_9: Fault):
    end fault(z_9) hand(pinger_2)
ok5():
    call script.Rebind.peek_other(ctx_0, self_1, pinger_2, other_3) @ℓ {
        ok(y_4) -> ok1(y_4)
        fault(y_6) -> fault2(y_6)
    }
}

script.Rebind.mate_after(Ctx, script.Rebind, Object) -> (int) {
start0(ctx_0: Ctx, self_1: script.Rebind, pinger_2: Object):
    ok_33: bool = check @rt.object_alive(pinger_2)
    case ok_33 {
        false() -> bad27()
        true() -> ok30()
    }
ok1():
    case ctx_0 {
        sync(i_29) -> go25()
        run(t_30) -> chk26(t_30)
    }
halt2(z_3: Reason):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel3()
    }
rel3():
    end stop(z_3)
got4(z_5: script.Rebind):
    ok_19: bool = check @rt.binding_live.script.Rebind(z_5)
    case ok_19 {
        false() -> bad14()
        true() -> ok17()
    }
got5(z_7: int):
    case ctx_0 {
        sync(i_12) -> go9()
        run(t_13) -> chk10(t_13)
    }
halt6(z_8: Reason):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel7()
    }
rel7():
    end stop(z_8)
rel8():
    end ok(z_7)
go9():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel8()
    }
chk10(z_9: &Task):
    plan_10: Empty+Reason = load rt.task_plan(z_9)
    case plan_10 {
        Empty() -> go9()
        Full(r_11) -> halt6(r_11)
    }
bad11():
    ask rt.fail.SlotEmpty(mate_after#func_3) @mate_after#func_3 {
        failed(y_14) -> failed12(y_14)
    }
failed12(z_15: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel13()
    }
rel13():
    end fault(z_15)
bad14():
    ask rt.fail.BindingTerminated(mate_after#func_3) @mate_after#func_3 {
        failed(y_17) -> failed15(y_17)
    }
failed15(z_18: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel16()
    }
rel16():
    end fault(z_18)
ok17():
    t_6: Empty+int = load member.script.Rebind.n(z_5)
    case t_6 {
        Empty() -> bad11()
        Full(o_16) -> got5(o_16)
    }
bad18():
    ask rt.fail.SlotEmpty(mate_after#func_2) @mate_after#func_2 {
        failed(y_20) -> failed19(y_20)
    }
failed19(z_21: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel20()
    }
rel20():
    end fault(z_21)
bad21():
    ask rt.fail.BindingTerminated(mate_after#func_2) @mate_after#func_2 {
        failed(y_23) -> failed22(y_23)
    }
failed22(z_24: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel23()
    }
rel23():
    end fault(z_24)
ok24():
    t_4: Empty+script.Rebind = load member.script.Rebind.mate(self_1)
    case t_4 {
        Empty() -> bad18()
        Full(o_22) -> got4(o_22)
    }
go25():
    ok_25: bool = check @rt.binding_live.script.Rebind(self_1)
    case ok_25 {
        false() -> bad21()
        true() -> ok24()
    }
chk26(z_26: &Task):
    plan_27: Empty+Reason = load rt.task_plan(z_26)
    case plan_27 {
        Empty() -> go25()
        Full(r_28) -> halt2(r_28)
    }
bad27():
    ask rt.fail.ObjectFreed(mate_after#func_1) @mate_after#func_1 {
        failed(y_31) -> failed28(y_31)
    }
failed28(z_32: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel29()
    }
rel29():
    end fault(z_32)
ok30():
    ask engine.call.Object.notification(pinger_2, 77, false) @mate_after#func_1 {
        ok() -> ok1()
    }
}

script.Rebind.extends.mate_after(Ctx, script.Rebind, Object) -> (int) {
start0(ctx_0: Ctx, self_1: script.Rebind, pinger_2: Object):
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
    call script.Rebind.mate_after(ctx_0, self_1, pinger_2) @ℓ {
        ok(y_3) -> ok1(y_3)
        fault(y_5) -> fault2(y_5)
    }
}

script.Rebind.give_after(Ctx, script.Rebind, Object, script.Rebind) -> (script.Rebind) {
start0(ctx_0: Ctx, self_1: script.Rebind, pinger_2: Object, other_3: script.Rebind):
    ok_18: bool = check @rt.object_alive(pinger_2)
    case ok_18 {
        false() -> bad11()
        true() -> ok14()
    }
ok1():
    case ctx_0 {
        sync(i_14) -> go9()
        run(t_15) -> chk10(t_15)
    }
halt2(z_4: Reason):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel3()
    }
rel3():
    end stop(z_4)
halt4(z_5: Reason):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel5()
    }
rel5():
    end stop(z_5)
rel6():
    end ok(other_3)
go7():
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel6()
    }
chk8(z_6: &Task):
    plan_7: Empty+Reason = load rt.task_plan(z_6)
    case plan_7 {
        Empty() -> go7()
        Full(r_8) -> halt4(r_8)
    }
go9():
    case ctx_0 {
        sync(i_9) -> go7()
        run(t_10) -> chk8(t_10)
    }
chk10(z_11: &Task):
    plan_12: Empty+Reason = load rt.task_plan(z_11)
    case plan_12 {
        Empty() -> go9()
        Full(r_13) -> halt2(r_13)
    }
bad11():
    ask rt.fail.ObjectFreed(give_after#func_1) @give_after#func_1 {
        failed(y_16) -> failed12(y_16)
    }
failed12(z_17: Fault):
    ask value.drop[Object](pinger_2) @ℓ {
        done() -> rel13()
    }
rel13():
    end fault(z_17)
ok14():
    ask engine.call.Object.notification(pinger_2, 77, false) @give_after#func_1 {
        ok() -> ok1()
    }
}

script.Rebind.extends.give_after(Ctx, script.Rebind, Object, script.Rebind) -> (script.Rebind) {
start0(ctx_0: Ctx, self_1: script.Rebind, pinger_2: Object, other_3: script.Rebind):
    ok_10: bool = check depthOk(@rt.depth())
    case ok_10 {
        false() -> bad3()
        true() -> ok5()
    }
ok1(z_5: script.Rebind):
    end ok(z_5)
fault2(z_7: Fault):
    end fault(z_7)
bad3():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_8) -> failed4(y_8)
    }
failed4(z_9: Fault):
    end fault(z_9) hand(pinger_2)
ok5():
    call script.Rebind.give_after(ctx_0, self_1, pinger_2, other_3) @ℓ {
        ok(y_4) -> ok1(y_4)
        fault(y_6) -> fault2(y_6)
    }
}

script.Rebind.read_now(Ctx, script.Rebind, script.Rebind) -> (int) {
start0(ctx_0: Ctx, self_1: script.Rebind, other_2: script.Rebind):
    ok_16: bool = check @rt.binding_live.script.Rebind(other_2)
    case ok_16 {
        false() -> bad7()
        true() -> ok9()
    }
got1(z_4: int):
    case ctx_0 {
        sync(i_9) -> go3()
        run(t_10) -> chk4(t_10)
    }
halt2(z_5: Reason):
    end stop(z_5)
go3():
    end ok(z_4)
chk4(z_6: &Task):
    plan_7: Empty+Reason = load rt.task_plan(z_6)
    case plan_7 {
        Empty() -> go3()
        Full(r_8) -> halt2(r_8)
    }
bad5():
    ask rt.fail.SlotEmpty(read_now#func_1) @read_now#func_1 {
        failed(y_11) -> failed6(y_11)
    }
failed6(z_12: Fault):
    end fault(z_12)
bad7():
    ask rt.fail.BindingTerminated(read_now#func_1) @read_now#func_1 {
        failed(y_14) -> failed8(y_14)
    }
failed8(z_15: Fault):
    end fault(z_15)
ok9():
    t_3: Empty+int = load member.script.Rebind.n(other_2)
    case t_3 {
        Empty() -> bad5()
        Full(o_13) -> got1(o_13)
    }
}

script.Rebind.extends.read_now(Ctx, script.Rebind, script.Rebind) -> (int) {
start0(ctx_0: Ctx, self_1: script.Rebind, other_2: script.Rebind):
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
    call script.Rebind.read_now(ctx_0, self_1, other_2) @ℓ {
        ok(y_3) -> ok1(y_3)
        fault(y_5) -> fault2(y_5)
    }
}

script.Rebind.linger(Ctx, script.Rebind) -> () {
start0(ctx_0: Ctx, self_1: script.Rebind):
    t_2: Object = pure view(self_1)
    ok_43: bool = check @rt.object_alive(t_2)
    case ok_43 {
        false() -> bad22()
        true() -> ok24()
    }
waiting1(z_4: Ticket[()]):
    case ctx_0 {
        sync(i_37) -> go19()
        run(t_38) -> chk20(t_38)
    }
halt2(z_5: Reason):
    end stop(z_5) hand(t_2)
woke3(z_6: ()):
    case ctx_0 {
        sync(i_21) -> go11()
        run(t_22) -> chk12(t_22)
    }
halt4(z_7: Reason):
    end stop(z_7) hand(t_2)
halt5(z_9: Reason):
    end stop(z_9) hand(t_2)
go6():
    end ok() hand(t_2)
chk7(z_10: &Task):
    plan_11: Empty+Reason = load rt.task_plan(z_10)
    case plan_11 {
        Empty() -> go6()
        Full(r_12) -> halt5(r_12)
    }
bad8():
    ask rt.fail.BindingTerminated(linger#func_4) @linger#func_4 {
        failed(y_15) -> failed9(y_15)
    }
failed9(z_16: Fault):
    end fault(z_16) hand(t_2)
ok10():
    old_8: Empty+int = swap member.script.Rebind.n(self_1, Full(77))
    case ctx_0 {
        sync(i_13) -> go6()
        run(t_14) -> chk7(t_14)
    }
go11():
    ok_17: bool = check @rt.binding_live.script.Rebind(self_1)
    case ok_17 {
        false() -> bad8()
        true() -> ok10()
    }
chk12(z_18: &Task):
    plan_19: Empty+Reason = load rt.task_plan(z_18)
    case plan_19 {
        Empty() -> go11()
        Full(r_20) -> halt4(r_20)
    }
stopped13(z_23: Reason):
    end stop(z_23) hand(t_2)
deep14():
    ask rt.fail.CallDepth(linger#func_3) @linger#func_3 {
        failed(y_24) -> failed15(y_24)
    }
failed15(z_25: Fault):
    end fault(z_25) hand(t_2)
halt16(z_28: Reason):
    end stop(z_28) hand(t_2)
go17():
    park z_4 {
        resume(v_26) -> woke3(v_26),
        stop(why_27) -> stopped13(why_27),
        deep -> deep14()
    }
chk18(z_29: &Task):
    plan_30: Empty+Reason = load rt.task_plan(z_29)
    case plan_30 {
        Empty() -> go17()
        Full(r_31) -> halt16(r_31)
    }
go19():
    case ctx_0 {
        sync(i_32) -> go17()
        run(t_33) -> chk18(t_33)
    }
chk20(z_34: &Task):
    plan_35: Empty+Reason = load rt.task_plan(z_34)
    case plan_35 {
        Empty() -> go19()
        Full(r_36) -> halt2(r_36)
    }
failed21(z_40: Fault):
    end fault(z_40) hand(t_2)
bad22():
    ask rt.fail.SignalSourceGone(linger#func_2) @linger#func_2 {
        failed(y_41) -> failed23(y_41)
    }
failed23(z_42: Fault):
    end fault(z_42) hand(t_2)
ok24():
    ask task.wait_signal.Node.renamed(t_2) @linger#func_2 {
        waiting(y_3) -> waiting1(y_3)
        failed(y_39) -> failed21(y_39)
    }
}

script.Rebind.start_linger(Ctx, script.Rebind, script.Rebind) -> () {
start0(ctx_0: Ctx, self_1: script.Rebind, other_2: script.Rebind):
    ask task.start.script.Rebind.linger(ctx_0, other_2) @start_linger#func_1 {
        started(y_3) -> started1(y_3)
        failed(y_27) -> failed18(y_27)
    }
started1(z_4: Task[()]):
    case ctx_0 {
        sync(i_25) -> go16()
        run(t_26) -> chk17(t_26)
    }
halt2(z_5: Reason):
    o_6: Task = pure view(z_4)
    ask task.release(o_6) @ℓ {
        done() -> rel3()
    }
rel3():
    end stop(z_5)
done4():
    case ctx_0 {
        sync(i_18) -> go12()
        run(t_19) -> chk13(t_19)
    }
halt5(z_8: Reason):
    ask task.release(t_7) @ℓ {
        done() -> rel6()
    }
rel6():
    end stop(z_8)
halt7(z_9: Reason):
    ask task.release(t_7) @ℓ {
        done() -> rel8()
    }
rel8():
    end stop(z_9)
rel9():
    end ok()
go10():
    ask task.release(t_7) @ℓ {
        done() -> rel9()
    }
chk11(z_10: &Task):
    plan_11: Empty+Reason = load rt.task_plan(z_10)
    case plan_11 {
        Empty() -> go10()
        Full(r_12) -> halt7(r_12)
    }
go12():
    case ctx_0 {
        sync(i_13) -> go10()
        run(t_14) -> chk11(t_14)
    }
chk13(z_15: &Task):
    plan_16: Empty+Reason = load rt.task_plan(z_15)
    case plan_16 {
        Empty() -> go12()
        Full(r_17) -> halt5(r_17)
    }
failed14(z_21: Fault):
    ask task.release(t_7) @ℓ {
        done() -> rel15()
    }
rel15():
    end fault(z_21)
go16():
    t_7: Task = pure view(z_4)
    ask task.detach(t_7, other_2) @start_linger#func_3 {
        done() -> done4()
        failed(y_20) -> failed14(y_20)
    }
chk17(z_22: &Task):
    plan_23: Empty+Reason = load rt.task_plan(z_22)
    case plan_23 {
        Empty() -> go16()
        Full(r_24) -> halt2(r_24)
    }
failed18(z_28: Fault):
    end fault(z_28)
}

script.Rebind.extends.start_linger(Ctx, script.Rebind, script.Rebind) -> () {
start0(ctx_0: Ctx, self_1: script.Rebind, other_2: script.Rebind):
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
    call script.Rebind.start_linger(ctx_0, self_1, other_2) @ℓ {
        ok() -> ok1()
        fault(y_3) -> fault2(y_3)
    }
}
