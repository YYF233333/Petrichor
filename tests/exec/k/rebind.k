type Object = class
type Node = class extends Object
type script.Rebind = class extends Node bound
type Task[R] = class
storage member.script.Rebind.n(script.Rebind): int shared pre @rt.binding_live.script.Rebind(#0) else BindingTerminated empty SlotEmpty
storage member.script.Rebind.mate(script.Rebind): script.Rebind shared pre @rt.binding_live.script.Rebind(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Rebind(script.Rebind): bool ro shared empty BindingTerminated
storage rt.object_alive(Object): bool ro shared
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request rt.fail.SignalSourceGone(Site) fails SignalSourceGone { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request task.start.script.Rebind.mark(Ctx, script.Rebind) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.start.script.Rebind.linger(Ctx, script.Rebind) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.detach(Task, script.Rebind) borrow [0, 1] { done() failed(Fault) fault }
request task.release(Task) take [0] yields releases { done() }
request task.wait_signal.Node.renamed(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request engine.call.Object.notification(Object, int, bool) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok() }
request engine.call.Node.is_inside_tree(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(bool) }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Rebind.var.n(Ctx, script.Rebind) -> (int) delta 1 { ok fault stop }
contract script.Rebind.class.new(Ctx, script.Rebind) -> () ctx sync final { ok fault }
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
block script.Rebind.class.new ok1 uses [ctx_0, self_1]
block script.Rebind.class.new bad2 uses [ctx_0, self_1, z_3]
block script.Rebind.class.new ok4 uses [ctx_0, self_1, z_3] facts [@rt.binding_live.script.Rebind(self_1)]
block script.Rebind.class.new bad6 uses [ctx_0, self_1]
block script.Rebind.class.new ok8 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Rebind.read_after ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.read_after halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.read_after got3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.read_after halt4 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.read_after go5 uses [ctx_0, self_1, pinger_2, other_3, z_6]
block script.Rebind.read_after chk6 uses [ctx_0, self_1, pinger_2, other_3, z_6] facts [isRun(ctx_0)]
block script.Rebind.read_after bad7 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.read_after bad9 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.read_after ok11 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.binding_live.script.Rebind(other_3)]
block script.Rebind.read_after go12 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.read_after chk13 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Rebind.read_after bad14 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.read_after ok16 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.object_alive(pinger_2)]
block script.Rebind.extends.read_after ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.read_after bad3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.read_after ok5 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Rebind.write_after ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.write_after halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.write_after halt3 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.write_after go4 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.write_after chk5 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Rebind.write_after bad6 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.write_after ok8 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.binding_live.script.Rebind(other_3)]
block script.Rebind.write_after go9 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.write_after chk10 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Rebind.write_after bad11 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.write_after ok13 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.object_alive(pinger_2)]
block script.Rebind.extends.write_after ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.write_after bad3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.write_after ok5 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Rebind.one halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.one go2 uses [ctx_0, self_1]
block script.Rebind.one chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Rebind.call_after ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.call_after out3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after got4 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after false5 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after true7 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after ok8 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after halt9 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.call_after go10 uses [ctx_0, self_1, pinger_2, other_3, z_10]
block script.Rebind.call_after chk11 uses [ctx_0, self_1, pinger_2, other_3, z_10] facts [isRun(ctx_0)]
block script.Rebind.call_after stop13 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.call_after bad14 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after ok16 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Rebind.call_after bad17 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after halt19 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.call_after go20 uses [ctx_0, self_1, pinger_2, other_3, r_27]
block script.Rebind.call_after chk21 uses [ctx_0, self_1, pinger_2, other_3, r_27] facts [isRun(ctx_0)]
block script.Rebind.call_after go22 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after chk23 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Rebind.call_after bad24 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.call_after ok26 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.object_alive(pinger_2)]
block script.Rebind.extends.call_after ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.call_after bad3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.call_after ok5 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Rebind.mark halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.mark go2 uses [ctx_0, self_1]
block script.Rebind.mark chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Rebind.mark bad4 uses [ctx_0, self_1]
block script.Rebind.mark ok6 uses [ctx_0, self_1] facts [@rt.binding_live.script.Rebind(self_1)]
block script.Rebind.start_after ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.start_after halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_after started3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.start_after halt4 uses [z_6, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_after rel5 uses [z_7, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_after done6 uses [ctx_0, self_1, pinger_2, other_3, t_9]
block script.Rebind.start_after halt7 uses [t_9, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_after rel8 uses [z_10, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_after halt9 uses [t_9, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_after rel10 uses [z_11, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.start_after go12 uses [ctx_0, self_1, pinger_2, other_3, t_9]
block script.Rebind.start_after chk13 uses [ctx_0, self_1, pinger_2, other_3, t_9] facts [isRun(ctx_0)]
block script.Rebind.start_after go14 uses [ctx_0, self_1, pinger_2, other_3, t_9]
block script.Rebind.start_after chk15 uses [ctx_0, self_1, pinger_2, other_3, t_9] facts [isRun(ctx_0)]
block script.Rebind.start_after failed16 uses [t_9]
block script.Rebind.start_after rel17 uses [z_23]
block script.Rebind.start_after go18 uses [ctx_0, self_1, pinger_2, other_3, z_6]
block script.Rebind.start_after chk19 uses [ctx_0, self_1, pinger_2, other_3, z_6] facts [isRun(ctx_0)]
block script.Rebind.start_after go21 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.start_after chk22 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Rebind.start_after bad23 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.start_after ok25 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.object_alive(pinger_2)]
block script.Rebind.extends.start_after ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.start_after bad3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.start_after ok5 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Rebind.detach_after started1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.detach_after halt2 uses [z_5, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after rel3 uses [z_6, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after ok4 uses [ctx_0, self_1, pinger_2, other_3, t_8]
block script.Rebind.detach_after halt5 uses [t_8, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after rel6 uses [z_9, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after done7 uses [ctx_0, self_1, pinger_2, other_3, t_8]
block script.Rebind.detach_after halt8 uses [t_8, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after rel9 uses [z_10, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after halt10 uses [t_8, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after rel11 uses [z_11, ctx_0] facts [isRun(ctx_0)]
block script.Rebind.detach_after go13 uses [ctx_0, self_1, pinger_2, other_3, t_8]
block script.Rebind.detach_after chk14 uses [ctx_0, self_1, pinger_2, other_3, t_8] facts [isRun(ctx_0)]
block script.Rebind.detach_after go15 uses [ctx_0, self_1, pinger_2, other_3, t_8]
block script.Rebind.detach_after chk16 uses [ctx_0, self_1, pinger_2, other_3, t_8] facts [isRun(ctx_0)]
block script.Rebind.detach_after failed17 uses [t_8]
block script.Rebind.detach_after rel18 uses [z_23]
block script.Rebind.detach_after go19 uses [ctx_0, self_1, pinger_2, other_3, t_8]
block script.Rebind.detach_after chk20 uses [ctx_0, self_1, pinger_2, other_3, t_8] facts [isRun(ctx_0)]
block script.Rebind.detach_after bad21 uses [ctx_0, self_1, pinger_2, other_3, t_8]
block script.Rebind.detach_after failed22 uses [t_8]
block script.Rebind.detach_after rel23 uses [z_30]
block script.Rebind.detach_after ok24 uses [ctx_0, self_1, pinger_2, other_3, t_8] facts [@rt.object_alive(pinger_2)]
block script.Rebind.detach_after go25 uses [ctx_0, self_1, pinger_2, other_3, z_5]
block script.Rebind.detach_after chk26 uses [ctx_0, self_1, pinger_2, other_3, z_5] facts [isRun(ctx_0)]
block script.Rebind.extends.detach_after ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.detach_after bad3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.detach_after ok5 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Rebind.peek ok1 uses [ctx_0, self_1, pinger_2]
block script.Rebind.peek halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.peek ok3 uses [ctx_0, self_1, pinger_2]
block script.Rebind.peek halt4 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.peek got5 uses [ctx_0, self_1, pinger_2, z_6]
block script.Rebind.peek halt6 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.peek go7 uses [ctx_0, self_1, pinger_2, z_6, z_9]
block script.Rebind.peek chk8 uses [ctx_0, self_1, pinger_2, z_6, z_9] facts [isRun(ctx_0)]
block script.Rebind.peek bad9 uses [ctx_0, self_1, pinger_2, z_6]
block script.Rebind.peek bad11 uses [ctx_0, self_1, pinger_2, z_6]
block script.Rebind.peek ok13 uses [ctx_0, self_1, pinger_2, z_6] facts [@rt.binding_live.script.Rebind(self_1)]
block script.Rebind.peek go14 uses [ctx_0, self_1, pinger_2, z_6]
block script.Rebind.peek chk15 uses [ctx_0, self_1, pinger_2, z_6] facts [isRun(ctx_0)]
block script.Rebind.peek bad16 uses [ctx_0, self_1, pinger_2, t_4]
block script.Rebind.peek ok18 uses [ctx_0, self_1, pinger_2, t_4] facts [@rt.object_alive(t_4)]
block script.Rebind.peek go19 uses [ctx_0, self_1, pinger_2]
block script.Rebind.peek chk20 uses [ctx_0, self_1, pinger_2] facts [isRun(ctx_0)]
block script.Rebind.peek bad21 uses [ctx_0, self_1, pinger_2]
block script.Rebind.peek ok23 uses [ctx_0, self_1, pinger_2] facts [@rt.object_alive(pinger_2)]
block script.Rebind.peek_other out1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.peek_other got2 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.peek_other false3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.peek_other true5 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.peek_other ok6 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.peek_other halt7 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.peek_other go8 uses [ctx_0, self_1, pinger_2, other_3, z_9]
block script.Rebind.peek_other chk9 uses [ctx_0, self_1, pinger_2, other_3, z_9] facts [isRun(ctx_0)]
block script.Rebind.peek_other stop11 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.peek_other bad12 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.peek_other ok14 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Rebind.peek_other bad15 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.peek_other halt17 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.peek_other go18 uses [ctx_0, self_1, pinger_2, other_3, r_26]
block script.Rebind.peek_other chk19 uses [ctx_0, self_1, pinger_2, other_3, r_26] facts [isRun(ctx_0)]
block script.Rebind.extends.peek_other ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.peek_other bad3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.peek_other ok5 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Rebind.mate_after ok1 uses [ctx_0, self_1, pinger_2]
block script.Rebind.mate_after halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.mate_after got3 uses [ctx_0, self_1, pinger_2]
block script.Rebind.mate_after got4 uses [ctx_0, self_1, pinger_2, z_5]
block script.Rebind.mate_after halt5 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.mate_after go6 uses [ctx_0, self_1, pinger_2, z_7]
block script.Rebind.mate_after chk7 uses [ctx_0, self_1, pinger_2, z_7] facts [isRun(ctx_0)]
block script.Rebind.mate_after bad8 uses [ctx_0, self_1, pinger_2, z_5]
block script.Rebind.mate_after bad10 uses [ctx_0, self_1, pinger_2, z_5]
block script.Rebind.mate_after ok12 uses [ctx_0, self_1, pinger_2, z_5] facts [@rt.binding_live.script.Rebind(z_5)]
block script.Rebind.mate_after bad13 uses [ctx_0, self_1, pinger_2]
block script.Rebind.mate_after bad15 uses [ctx_0, self_1, pinger_2]
block script.Rebind.mate_after ok17 uses [ctx_0, self_1, pinger_2] facts [@rt.binding_live.script.Rebind(self_1)]
block script.Rebind.mate_after go18 uses [ctx_0, self_1, pinger_2]
block script.Rebind.mate_after chk19 uses [ctx_0, self_1, pinger_2] facts [isRun(ctx_0)]
block script.Rebind.mate_after bad20 uses [ctx_0, self_1, pinger_2]
block script.Rebind.mate_after ok22 uses [ctx_0, self_1, pinger_2] facts [@rt.object_alive(pinger_2)]
block script.Rebind.extends.mate_after ok1 uses [ctx_0, self_1, pinger_2]
block script.Rebind.extends.mate_after bad3 uses [ctx_0, self_1, pinger_2]
block script.Rebind.extends.mate_after ok5 uses [ctx_0, self_1, pinger_2] facts [depthOk(@rt.depth())]
block script.Rebind.give_after ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.give_after halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.give_after halt3 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.give_after go4 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.give_after chk5 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Rebind.give_after go6 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.give_after chk7 uses [ctx_0, self_1, pinger_2, other_3] facts [isRun(ctx_0)]
block script.Rebind.give_after bad8 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.give_after ok10 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.object_alive(pinger_2)]
block script.Rebind.extends.give_after ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Rebind.extends.give_after bad3 uses [ctx_0, self_1, pinger_2, other_3]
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
block script.Rebind.linger waiting1 uses [ctx_0, self_1]
block script.Rebind.linger halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.linger woke3 uses [ctx_0, self_1]
block script.Rebind.linger halt4 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.linger halt5 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.linger go6 uses [ctx_0, self_1]
block script.Rebind.linger chk7 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Rebind.linger bad8 uses [ctx_0, self_1]
block script.Rebind.linger ok10 uses [ctx_0, self_1] facts [@rt.binding_live.script.Rebind(self_1)]
block script.Rebind.linger go11 uses [ctx_0, self_1, z_6]
block script.Rebind.linger chk12 uses [ctx_0, self_1, z_6] facts [isRun(ctx_0)]
block script.Rebind.linger deep14 uses [ctx_0, self_1, z_4]
block script.Rebind.linger halt16 uses [ctx_0] facts [isRun(ctx_0)]
block script.Rebind.linger go17 uses [ctx_0, self_1, z_4]
block script.Rebind.linger chk18 uses [ctx_0, self_1, z_4] facts [isRun(ctx_0)]
block script.Rebind.linger go19 uses [ctx_0, self_1, z_4]
block script.Rebind.linger chk20 uses [ctx_0, self_1, z_4] facts [isRun(ctx_0)]
block script.Rebind.linger bad22 uses [ctx_0, self_1, t_2]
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

script.Rebind.class.new(Ctx, script.Rebind) -> () {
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
        false() -> bad14()
        true() -> ok16()
    }
ok1():
    case ctx_0 {
        sync(i_22) -> go12()
        run(t_23) -> chk13(t_23)
    }
halt2(z_4: Reason):
    end stop(z_4)
got3(z_6: int):
    case ctx_0 {
        sync(i_11) -> go5()
        run(t_12) -> chk6(t_12)
    }
halt4(z_7: Reason):
    end stop(z_7)
go5():
    end ok(z_6)
chk6(z_8: &Task):
    plan_9: Empty+Reason = load rt.task_plan(z_8)
    case plan_9 {
        Empty() -> go5()
        Full(r_10) -> halt4(r_10)
    }
bad7():
    ask rt.fail.SlotEmpty(read_after#func_2) @read_after#func_2 {
        failed(y_13) -> failed8(y_13)
    }
failed8(z_14: Fault):
    end fault(z_14)
bad9():
    ask rt.fail.BindingTerminated(read_after#func_2) @read_after#func_2 {
        failed(y_16) -> failed10(y_16)
    }
failed10(z_17: Fault):
    end fault(z_17)
ok11():
    t_5: Empty+int = load member.script.Rebind.n(other_3)
    case t_5 {
        Empty() -> bad7()
        Full(o_15) -> got3(o_15)
    }
go12():
    ok_18: bool = check @rt.binding_live.script.Rebind(other_3)
    case ok_18 {
        false() -> bad9()
        true() -> ok11()
    }
chk13(z_19: &Task):
    plan_20: Empty+Reason = load rt.task_plan(z_19)
    case plan_20 {
        Empty() -> go12()
        Full(r_21) -> halt2(r_21)
    }
bad14():
    ask rt.fail.ObjectFreed(read_after#func_1) @read_after#func_1 {
        failed(y_24) -> failed15(y_24)
    }
failed15(z_25: Fault):
    end fault(z_25)
ok16():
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
    end fault(z_9)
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
        false() -> bad11()
        true() -> ok13()
    }
ok1():
    case ctx_0 {
        sync(i_18) -> go9()
        run(t_19) -> chk10(t_19)
    }
halt2(z_4: Reason):
    end stop(z_4)
halt3(z_6: Reason):
    end stop(z_6)
go4():
    end ok()
chk5(z_7: &Task):
    plan_8: Empty+Reason = load rt.task_plan(z_7)
    case plan_8 {
        Empty() -> go4()
        Full(r_9) -> halt3(r_9)
    }
bad6():
    ask rt.fail.BindingTerminated(write_after#func_2) @write_after#func_2 {
        failed(y_12) -> failed7(y_12)
    }
failed7(z_13: Fault):
    end fault(z_13)
ok8():
    old_5: Empty+int = swap member.script.Rebind.n(other_3, Full(42))
    case ctx_0 {
        sync(i_10) -> go4()
        run(t_11) -> chk5(t_11)
    }
go9():
    ok_14: bool = check @rt.binding_live.script.Rebind(other_3)
    case ok_14 {
        false() -> bad6()
        true() -> ok8()
    }
chk10(z_15: &Task):
    plan_16: Empty+Reason = load rt.task_plan(z_15)
    case plan_16 {
        Empty() -> go9()
        Full(r_17) -> halt2(r_17)
    }
bad11():
    ask rt.fail.ObjectFreed(write_after#func_1) @write_after#func_1 {
        failed(y_20) -> failed12(y_20)
    }
failed12(z_21: Fault):
    end fault(z_21)
ok13():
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
    end fault(z_7)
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
        false() -> bad24()
        true() -> ok26()
    }
ok1():
    case ctx_0 {
        sync(i_37) -> go22()
        run(t_38) -> chk23(t_38)
    }
halt2(z_4: Reason):
    end stop(z_4)
out3(r_27: int):
    case ctx_0 {
        sync(i_32) -> go20()
        run(t_33) -> chk21(t_33)
    }
got4(z_6: bool):
    case z_6 {
        false() -> false5()
        true() -> true7()
    }
false5():
    ask rt.fail.BindingTerminated(call_after#func_2) @call_after#func_2 {
        failed(y_7) -> failed6(y_7)
    }
failed6(z_8: Fault):
    end fault(z_8)
true7():
    ok_23: bool = check depthOk(@rt.depth())
    case ok_23 {
        false() -> bad14()
        true() -> ok16()
    }
ok8(z_10: int):
    case ctx_0 {
        sync(i_15) -> go10()
        run(t_16) -> chk11(t_16)
    }
halt9(z_11: Reason):
    end stop(z_11)
go10():
    jump out3(z_10)
chk11(z_12: &Task):
    plan_13: Empty+Reason = load rt.task_plan(z_12)
    case plan_13 {
        Empty() -> go10()
        Full(r_14) -> halt9(r_14)
    }
fault12(z_18: Fault):
    end fault(z_18)
stop13(z_20: Reason):
    end stop(z_20)
bad14():
    ask rt.fail.CallDepth(call_after#func_2) @call_after#func_2 {
        failed(y_21) -> failed15(y_21)
    }
failed15(z_22: Fault):
    end fault(z_22)
ok16():
    call script.Rebind.one(ctx_0, other_3) @call_after#func_2 {
        ok(y_9) -> ok8(y_9)
        fault(y_17) -> fault12(y_17)
        stop(y_19) -> stop13(y_19)
    }
bad17():
    ask rt.fail.BindingTerminated(call_after#func_2) @call_after#func_2 {
        failed(y_24) -> failed18(y_24)
    }
failed18(z_25: Fault):
    end fault(z_25)
halt19(z_28: Reason):
    end stop(z_28)
go20():
    end ok(r_27)
chk21(z_29: &Task):
    plan_30: Empty+Reason = load rt.task_plan(z_29)
    case plan_30 {
        Empty() -> go20()
        Full(r_31) -> halt19(r_31)
    }
go22():
    t_5: Empty+bool = load rt.binding_live.script.Rebind(other_3)
    case t_5 {
        Empty() -> bad17()
        Full(o_26) -> got4(o_26)
    }
chk23(z_34: &Task):
    plan_35: Empty+Reason = load rt.task_plan(z_34)
    case plan_35 {
        Empty() -> go22()
        Full(r_36) -> halt2(r_36)
    }
bad24():
    ask rt.fail.ObjectFreed(call_after#func_1) @call_after#func_1 {
        failed(y_39) -> failed25(y_39)
    }
failed25(z_40: Fault):
    end fault(z_40)
ok26():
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
    end fault(z_9)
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
        false() -> bad23()
        true() -> ok25()
    }
ok1():
    case ctx_0 {
        sync(i_34) -> go21()
        run(t_35) -> chk22(t_35)
    }
halt2(z_4: Reason):
    end stop(z_4)
started3(z_6: Task[()]):
    case ctx_0 {
        sync(i_27) -> go18()
        run(t_28) -> chk19(t_28)
    }
halt4(z_7: Reason):
    o_8: Task = pure view(z_6)
    ask task.release(o_8) @ℓ {
        done() -> rel5()
    }
rel5():
    end stop(z_7)
done6():
    case ctx_0 {
        sync(i_20) -> go14()
        run(t_21) -> chk15(t_21)
    }
halt7(z_10: Reason):
    ask task.release(t_9) @ℓ {
        done() -> rel8()
    }
rel8():
    end stop(z_10)
halt9(z_11: Reason):
    ask task.release(t_9) @ℓ {
        done() -> rel10()
    }
rel10():
    end stop(z_11)
rel11():
    end ok()
go12():
    ask task.release(t_9) @ℓ {
        done() -> rel11()
    }
chk13(z_12: &Task):
    plan_13: Empty+Reason = load rt.task_plan(z_12)
    case plan_13 {
        Empty() -> go12()
        Full(r_14) -> halt9(r_14)
    }
go14():
    case ctx_0 {
        sync(i_15) -> go12()
        run(t_16) -> chk13(t_16)
    }
chk15(z_17: &Task):
    plan_18: Empty+Reason = load rt.task_plan(z_17)
    case plan_18 {
        Empty() -> go14()
        Full(r_19) -> halt7(r_19)
    }
failed16(z_23: Fault):
    ask task.release(t_9) @ℓ {
        done() -> rel17()
    }
rel17():
    end fault(z_23)
go18():
    t_9: Task = pure view(z_6)
    ask task.detach(t_9, self_1) @start_after#func_4 {
        done() -> done6()
        failed(y_22) -> failed16(y_22)
    }
chk19(z_24: &Task):
    plan_25: Empty+Reason = load rt.task_plan(z_24)
    case plan_25 {
        Empty() -> go18()
        Full(r_26) -> halt4(r_26)
    }
failed20(z_30: Fault):
    end fault(z_30)
go21():
    ask task.start.script.Rebind.mark(ctx_0, other_3) @start_after#func_2 {
        started(y_5) -> started3(y_5)
        failed(y_29) -> failed20(y_29)
    }
chk22(z_31: &Task):
    plan_32: Empty+Reason = load rt.task_plan(z_31)
    case plan_32 {
        Empty() -> go21()
        Full(r_33) -> halt2(r_33)
    }
bad23():
    ask rt.fail.ObjectFreed(start_after#func_1) @start_after#func_1 {
        failed(y_36) -> failed24(y_36)
    }
failed24(z_37: Fault):
    end fault(z_37)
ok25():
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
    end fault(z_7)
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
        failed(y_37) -> failed27(y_37)
    }
started1(z_5: Task[()]):
    case ctx_0 {
        sync(i_35) -> go25()
        run(t_36) -> chk26(t_36)
    }
halt2(z_6: Reason):
    o_7: Task = pure view(z_5)
    ask task.release(o_7) @ℓ {
        done() -> rel3()
    }
rel3():
    end stop(z_6)
ok4():
    case ctx_0 {
        sync(i_27) -> go19()
        run(t_28) -> chk20(t_28)
    }
halt5(z_9: Reason):
    ask task.release(t_8) @ℓ {
        done() -> rel6()
    }
rel6():
    end stop(z_9)
done7():
    case ctx_0 {
        sync(i_20) -> go15()
        run(t_21) -> chk16(t_21)
    }
halt8(z_10: Reason):
    ask task.release(t_8) @ℓ {
        done() -> rel9()
    }
rel9():
    end stop(z_10)
halt10(z_11: Reason):
    ask task.release(t_8) @ℓ {
        done() -> rel11()
    }
rel11():
    end stop(z_11)
rel12():
    end ok()
go13():
    ask task.release(t_8) @ℓ {
        done() -> rel12()
    }
chk14(z_12: &Task):
    plan_13: Empty+Reason = load rt.task_plan(z_12)
    case plan_13 {
        Empty() -> go13()
        Full(r_14) -> halt10(r_14)
    }
go15():
    case ctx_0 {
        sync(i_15) -> go13()
        run(t_16) -> chk14(t_16)
    }
chk16(z_17: &Task):
    plan_18: Empty+Reason = load rt.task_plan(z_17)
    case plan_18 {
        Empty() -> go15()
        Full(r_19) -> halt8(r_19)
    }
failed17(z_23: Fault):
    ask task.release(t_8) @ℓ {
        done() -> rel18()
    }
rel18():
    end fault(z_23)
go19():
    ask task.detach(t_8, other_3) @detach_after#func_4 {
        done() -> done7()
        failed(y_22) -> failed17(y_22)
    }
chk20(z_24: &Task):
    plan_25: Empty+Reason = load rt.task_plan(z_24)
    case plan_25 {
        Empty() -> go19()
        Full(r_26) -> halt5(r_26)
    }
bad21():
    ask rt.fail.ObjectFreed(detach_after#func_3) @detach_after#func_3 {
        failed(y_29) -> failed22(y_29)
    }
failed22(z_30: Fault):
    ask task.release(t_8) @ℓ {
        done() -> rel23()
    }
rel23():
    end fault(z_30)
ok24():
    ask engine.call.Object.notification(pinger_2, 77, false) @detach_after#func_3 {
        ok() -> ok4()
    }
go25():
    t_8: Task = pure view(z_5)
    ok_31: bool = check @rt.object_alive(pinger_2)
    case ok_31 {
        false() -> bad21()
        true() -> ok24()
    }
chk26(z_32: &Task):
    plan_33: Empty+Reason = load rt.task_plan(z_32)
    case plan_33 {
        Empty() -> go25()
        Full(r_34) -> halt2(r_34)
    }
failed27(z_38: Fault):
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
    end fault(z_7)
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
        false() -> bad21()
        true() -> ok23()
    }
ok1():
    case ctx_0 {
        sync(i_33) -> go19()
        run(t_34) -> chk20(t_34)
    }
halt2(z_3: Reason):
    end stop(z_3)
ok3(z_6: bool):
    case ctx_0 {
        sync(i_25) -> go14()
        run(t_26) -> chk15(t_26)
    }
halt4(z_7: Reason):
    end stop(z_7)
got5(z_9: int):
    case ctx_0 {
        sync(i_14) -> go7()
        run(t_15) -> chk8(t_15)
    }
halt6(z_10: Reason):
    end stop(z_10)
go7():
    end ok(z_9)
chk8(z_11: &Task):
    plan_12: Empty+Reason = load rt.task_plan(z_11)
    case plan_12 {
        Empty() -> go7()
        Full(r_13) -> halt6(r_13)
    }
bad9():
    ask rt.fail.SlotEmpty(peek#func_4) @peek#func_4 {
        failed(y_16) -> failed10(y_16)
    }
failed10(z_17: Fault):
    end fault(z_17)
bad11():
    ask rt.fail.BindingTerminated(peek#func_4) @peek#func_4 {
        failed(y_19) -> failed12(y_19)
    }
failed12(z_20: Fault):
    end fault(z_20)
ok13():
    t_8: Empty+int = load member.script.Rebind.n(self_1)
    case t_8 {
        Empty() -> bad9()
        Full(o_18) -> got5(o_18)
    }
go14():
    ok_21: bool = check @rt.binding_live.script.Rebind(self_1)
    case ok_21 {
        false() -> bad11()
        true() -> ok13()
    }
chk15(z_22: &Task):
    plan_23: Empty+Reason = load rt.task_plan(z_22)
    case plan_23 {
        Empty() -> go14()
        Full(r_24) -> halt4(r_24)
    }
bad16():
    ask rt.fail.ObjectFreed(peek#func_3) @peek#func_3 {
        failed(y_27) -> failed17(y_27)
    }
failed17(z_28: Fault):
    end fault(z_28)
ok18():
    ask engine.call.Node.is_inside_tree(t_4) @peek#func_3 {
        ok(y_5) -> ok3(y_5)
    }
go19():
    t_4: Node = pure view(self_1)
    ok_29: bool = check @rt.object_alive(t_4)
    case ok_29 {
        false() -> bad16()
        true() -> ok18()
    }
chk20(z_30: &Task):
    plan_31: Empty+Reason = load rt.task_plan(z_30)
    case plan_31 {
        Empty() -> go19()
        Full(r_32) -> halt2(r_32)
    }
bad21():
    ask rt.fail.ObjectFreed(peek#func_1) @peek#func_1 {
        failed(y_35) -> failed22(y_35)
    }
failed22(z_36: Fault):
    end fault(z_36)
ok23():
    ask engine.call.Object.notification(pinger_2, 77, false) @peek#func_1 {
        ok() -> ok1()
    }
}

script.Rebind.peek_other(Ctx, script.Rebind, Object, script.Rebind) -> (int) {
start0(ctx_0: Ctx, self_1: script.Rebind, pinger_2: Object, other_3: script.Rebind):
    t_4: Empty+bool = load rt.binding_live.script.Rebind(other_3)
    case t_4 {
        Empty() -> bad15()
        Full(o_25) -> got2(o_25)
    }
out1(r_26: int):
    case ctx_0 {
        sync(i_31) -> go18()
        run(t_32) -> chk19(t_32)
    }
got2(z_5: bool):
    case z_5 {
        false() -> false3()
        true() -> true5()
    }
false3():
    ask rt.fail.BindingTerminated(peek_other#func_1) @peek_other#func_1 {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    end fault(z_7)
true5():
    ok_22: bool = check depthOk(@rt.depth())
    case ok_22 {
        false() -> bad12()
        true() -> ok14()
    }
ok6(z_9: int):
    case ctx_0 {
        sync(i_14) -> go8()
        run(t_15) -> chk9(t_15)
    }
halt7(z_10: Reason):
    end stop(z_10)
go8():
    jump out1(z_9)
chk9(z_11: &Task):
    plan_12: Empty+Reason = load rt.task_plan(z_11)
    case plan_12 {
        Empty() -> go8()
        Full(r_13) -> halt7(r_13)
    }
fault10(z_17: Fault):
    end fault(z_17)
stop11(z_19: Reason):
    end stop(z_19)
bad12():
    ask rt.fail.CallDepth(peek_other#func_1) @peek_other#func_1 {
        failed(y_20) -> failed13(y_20)
    }
failed13(z_21: Fault):
    end fault(z_21)
ok14():
    call script.Rebind.peek(ctx_0, other_3, pinger_2) @peek_other#func_1 {
        ok(y_8) -> ok6(y_8)
        fault(y_16) -> fault10(y_16)
        stop(y_18) -> stop11(y_18)
    }
bad15():
    ask rt.fail.BindingTerminated(peek_other#func_1) @peek_other#func_1 {
        failed(y_23) -> failed16(y_23)
    }
failed16(z_24: Fault):
    end fault(z_24)
halt17(z_27: Reason):
    end stop(z_27)
go18():
    end ok(r_26)
chk19(z_28: &Task):
    plan_29: Empty+Reason = load rt.task_plan(z_28)
    case plan_29 {
        Empty() -> go18()
        Full(r_30) -> halt17(r_30)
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
    end fault(z_9)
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
        false() -> bad20()
        true() -> ok22()
    }
ok1():
    case ctx_0 {
        sync(i_29) -> go18()
        run(t_30) -> chk19(t_30)
    }
halt2(z_3: Reason):
    end stop(z_3)
got3(z_5: script.Rebind):
    ok_19: bool = check @rt.binding_live.script.Rebind(z_5)
    case ok_19 {
        false() -> bad10()
        true() -> ok12()
    }
got4(z_7: int):
    case ctx_0 {
        sync(i_12) -> go6()
        run(t_13) -> chk7(t_13)
    }
halt5(z_8: Reason):
    end stop(z_8)
go6():
    end ok(z_7)
chk7(z_9: &Task):
    plan_10: Empty+Reason = load rt.task_plan(z_9)
    case plan_10 {
        Empty() -> go6()
        Full(r_11) -> halt5(r_11)
    }
bad8():
    ask rt.fail.SlotEmpty(mate_after#func_3) @mate_after#func_3 {
        failed(y_14) -> failed9(y_14)
    }
failed9(z_15: Fault):
    end fault(z_15)
bad10():
    ask rt.fail.BindingTerminated(mate_after#func_3) @mate_after#func_3 {
        failed(y_17) -> failed11(y_17)
    }
failed11(z_18: Fault):
    end fault(z_18)
ok12():
    t_6: Empty+int = load member.script.Rebind.n(z_5)
    case t_6 {
        Empty() -> bad8()
        Full(o_16) -> got4(o_16)
    }
bad13():
    ask rt.fail.SlotEmpty(mate_after#func_2) @mate_after#func_2 {
        failed(y_20) -> failed14(y_20)
    }
failed14(z_21: Fault):
    end fault(z_21)
bad15():
    ask rt.fail.BindingTerminated(mate_after#func_2) @mate_after#func_2 {
        failed(y_23) -> failed16(y_23)
    }
failed16(z_24: Fault):
    end fault(z_24)
ok17():
    t_4: Empty+script.Rebind = load member.script.Rebind.mate(self_1)
    case t_4 {
        Empty() -> bad13()
        Full(o_22) -> got3(o_22)
    }
go18():
    ok_25: bool = check @rt.binding_live.script.Rebind(self_1)
    case ok_25 {
        false() -> bad15()
        true() -> ok17()
    }
chk19(z_26: &Task):
    plan_27: Empty+Reason = load rt.task_plan(z_26)
    case plan_27 {
        Empty() -> go18()
        Full(r_28) -> halt2(r_28)
    }
bad20():
    ask rt.fail.ObjectFreed(mate_after#func_1) @mate_after#func_1 {
        failed(y_31) -> failed21(y_31)
    }
failed21(z_32: Fault):
    end fault(z_32)
ok22():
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
    end fault(z_8)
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
        false() -> bad8()
        true() -> ok10()
    }
ok1():
    case ctx_0 {
        sync(i_14) -> go6()
        run(t_15) -> chk7(t_15)
    }
halt2(z_4: Reason):
    end stop(z_4)
halt3(z_5: Reason):
    end stop(z_5)
go4():
    end ok(other_3)
chk5(z_6: &Task):
    plan_7: Empty+Reason = load rt.task_plan(z_6)
    case plan_7 {
        Empty() -> go4()
        Full(r_8) -> halt3(r_8)
    }
go6():
    case ctx_0 {
        sync(i_9) -> go4()
        run(t_10) -> chk5(t_10)
    }
chk7(z_11: &Task):
    plan_12: Empty+Reason = load rt.task_plan(z_11)
    case plan_12 {
        Empty() -> go6()
        Full(r_13) -> halt2(r_13)
    }
bad8():
    ask rt.fail.ObjectFreed(give_after#func_1) @give_after#func_1 {
        failed(y_16) -> failed9(y_16)
    }
failed9(z_17: Fault):
    end fault(z_17)
ok10():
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
    end fault(z_9)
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
    end stop(z_5)
woke3(z_6: ()):
    case ctx_0 {
        sync(i_21) -> go11()
        run(t_22) -> chk12(t_22)
    }
halt4(z_7: Reason):
    end stop(z_7)
halt5(z_9: Reason):
    end stop(z_9)
go6():
    end ok()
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
    end fault(z_16)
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
    end stop(z_23)
deep14():
    ask rt.fail.CallDepth(linger#func_3) @linger#func_3 {
        failed(y_24) -> failed15(y_24)
    }
failed15(z_25: Fault):
    end fault(z_25)
halt16(z_28: Reason):
    end stop(z_28)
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
    end fault(z_40)
bad22():
    ask rt.fail.SignalSourceGone(linger#func_2) @linger#func_2 {
        failed(y_41) -> failed23(y_41)
    }
failed23(z_42: Fault):
    end fault(z_42)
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
