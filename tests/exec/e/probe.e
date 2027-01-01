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

script.Probe.tree_of(ctx: Ctx, self: script.Probe) -> (SceneTree) {
    let (h) = op[ask value.copy[Object]](op[load member.script.Probe.held](self) @ℓ) @ℓ in
    op[ask engine.call.Node.get_tree](op[view Node](self) @tree_of#func_1) @tree_of#func_2
}

script.Probe.extends.tree_of(ctx: Ctx, self: script.Probe) -> (SceneTree) {
    op[direct script.Probe.tree_of](ctx, self) @ℓ
}

script.Probe.rec(ctx: Ctx, self: script.Probe, n: int) -> (int) {
    case scope c_0 {
        op[leInt](n, 0) @rec#func_1
    } {
        true() -> 1
        false() -> scope s_0 {
            op[addInt](op[direct script.Probe.rec](ctx, self, op[subInt](n, 1) @rec#func_2) @rec#func_3, 1) @rec#func_4
        }
    }
}

script.Probe.extends.main(ctx: Ctx, self: script.Probe, n: int) -> (int) {
    op[direct script.Probe.rec](ctx, self, n) @ℓ
}

script.Probe._notification(ctx: Ctx, self: script.Probe, what: int) -> () {
    case scope c_0 {
        op[ltInt](100000, what) @_notification#func_1
    } {
        false() -> values()
        true() -> scope s_0 {
            op[ask engine.call.Object.notification](op[view Object](self) @_notification#func_2, op[subInt](what, 1) @_notification#func_3, false) @_notification#func_4
        }
    }
}

script.Probe.extends._notification(ctx: Ctx, self: script.Probe, what: int) -> () {
    op[direct script.Probe._notification](ctx, self, what) @ℓ
}

script.Probe.wait_frame(ctx: Ctx, self: script.Probe) -> (int) {
    let (h) = op[ask value.copy[Object]](op[load member.script.Probe.held](self) @ℓ) @ℓ in
    seq(
        scope s_0 {
            await(op[ask task.wait_signal.SceneTree.process_frame](op[view Object](op[ask engine.call.Node.get_tree](op[view Node](self) @wait_frame#func_1) @wait_frame#func_2) @wait_frame#func_3) @wait_frame#func_4) @wait_frame#func_5
        },
        1
    )
}

script.Probe.start(ctx: Ctx, self: script.Probe) -> () {
    scope s_0 {
        op[ask task.detach](op[view Task](op[ask task.start.script.Probe.wait_frame](ctx, self) @start#func_1) @start#func_2, self) @start#func_3
    }
}

script.Probe.extends.start(ctx: Ctx, self: script.Probe) -> () {
    op[direct script.Probe.start](ctx, self) @ℓ
}

script.Probe.start_dropped(ctx: Ctx, self: script.Probe) -> () {
    scope s_0 {
        let (t_0) = op[view Task](op[ask task.start.script.Probe.wait_frame](ctx, self) @start_dropped#func_1) @start_dropped#func_2 in
        values()
    }
}

script.Probe.extends.start_dropped(ctx: Ctx, self: script.Probe) -> () {
    op[direct script.Probe.start_dropped](ctx, self) @ℓ
}

script.Probe.wait_ping(ctx: Ctx, self: script.Probe) -> (int) {
    seq(
        scope s_0 {
            await(op[ask task.wait_signal.Node.renamed](op[view Object](self) @wait_ping#func_1) @wait_ping#func_2) @wait_ping#func_3
        },
        2
    )
}

script.Probe.start_ping(ctx: Ctx, self: script.Probe) -> () {
    scope s_0 {
        op[ask task.detach](op[view Task](op[ask task.start.script.Probe.wait_ping](ctx, self) @start_ping#func_1) @start_ping#func_2, self) @start_ping#func_3
    }
}

script.Probe.extends.start_ping(ctx: Ctx, self: script.Probe) -> () {
    op[direct script.Probe.start_ping](ctx, self) @ℓ
}
