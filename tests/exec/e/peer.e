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

script.Peer.var.n(ctx: Ctx, self: script.Peer) -> (int) {
    5
}

script.Peer.class.attach(ctx: Ctx, self: script.Peer) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.Peer.n](self, op[direct script.Peer.var.n](ctx, self) @class#decl_1) @class#decl_2,
            values()
        )
    }
}

script.Peer.poke(ctx: Ctx, self: script.Peer, pinger: Object) -> (int) {
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @poke#func_1,
        op[load member.script.Peer.n](self) @poke#func_2
    )
}

script.Peer.extends.poke(ctx: Ctx, self: script.Peer, pinger: Object) -> (int) {
    op[direct script.Peer.poke](ctx, self, pinger) @ℓ
}

script.Peer.ping(ctx: Ctx, self: script.Peer, pinger: Object, other: Object) -> () {
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @ping#func_1,
        op[ask engine.call.Object.notification](other, 0, false) @ping#func_2
    )
}

script.Peer.extends.ping(ctx: Ctx, self: script.Peer, pinger: Object, other: Object) -> () {
    op[direct script.Peer.ping](ctx, self, pinger, other) @ℓ
}

script.Peer.watch(ctx: Ctx, self: script.Peer) -> () {
    seq(
        op[ask engine.call.Object.notification](op[ask value.copy[Object]](op[load member.script.Peer.pinger](self) @watch#func_1) @watch#func_1, 77, false) @watch#func_2,
        seq(
            await(op[ask task.wait_signal.Node.ready](op[view Object](op[load member.script.Peer.src](self) @watch#func_3) @watch#func_4) @watch#func_5) @watch#func_6,
            values()
        )
    )
}

script.Peer.start_watch(ctx: Ctx, self: script.Peer, pinger: Object, src: Node) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.Peer.pinger](self, pinger) @start_watch#func_1,
            seq(
                op[swapIn member.script.Peer.src](self, src) @start_watch#func_2,
                op[ask task.detach](op[view Task](op[ask task.start.script.Peer.watch](ctx, self) @start_watch#func_3) @start_watch#func_4, self) @start_watch#func_5
            )
        )
    }
}

script.Peer.extends.start_watch(ctx: Ctx, self: script.Peer, pinger: Object, src: Node) -> () {
    op[direct script.Peer.start_watch](ctx, self, pinger, src) @ℓ
}

script.Peer.child(ctx: Ctx, self: script.Peer) -> () {
    seq(
        await(op[ask task.wait_signal.Node.ready](op[view Object](self) @child#func_1) @child#func_2) @child#func_3,
        values()
    )
}

script.Peer.linger(ctx: Ctx, self: script.Peer) -> () {
    scope s_0 {
        let (c) = op[view Task](op[ask task.start.script.Peer.child](ctx, op[load member.script.Peer.mate](self) @linger#func_1) @linger#func_2) @linger#func_3 in
        seq(
            await(op[ask task.wait_signal.Resource.changed](op[ask value.copy[Object]](op[load member.script.Peer.pinger](self) @linger#func_4) @linger#func_4) @linger#func_5) @linger#func_6,
            op[ask engine.call.Object.notification](op[ask value.copy[Object]](op[load member.script.Peer.pinger](self) @linger#func_7) @linger#func_7, 77, false) @linger#func_8
        )
    }
}

script.Peer.start_linger(ctx: Ctx, self: script.Peer, pinger: Object, mate: script.Peer) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.Peer.pinger](self, pinger) @start_linger#func_1,
            seq(
                op[swapIn member.script.Peer.mate](self, mate) @start_linger#func_2,
                op[ask task.detach](op[view Task](op[ask task.start.script.Peer.linger](ctx, self) @start_linger#func_3) @start_linger#func_4, self) @start_linger#func_5
            )
        )
    }
}

script.Peer.extends.start_linger(ctx: Ctx, self: script.Peer, pinger: Object, mate: script.Peer) -> () {
    op[direct script.Peer.start_linger](ctx, self, pinger, mate) @ℓ
}

script.Peer.dive(ctx: Ctx, self: script.Peer, k: int, target: &Object) -> () {
    case scope c_0 {
        op[eqInt](k, 0) @dive#func_1
    } {
        false() -> scope s_1 {
            op[direct script.Peer.dive](ctx, self, op[subInt](k, 1) @dive#func_2, target) @dive#func_3
        }
        true() -> scope s_0 {
            op[ask engine.call.Object.notification](target, 13, false) @dive#func_4
        }
    }
}

script.Peer.extends.dive(ctx: Ctx, self: script.Peer, k: int, target: Object) -> () {
    op[direct script.Peer.dive](ctx, self, k, target) @ℓ
}
