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

script.Peer.var.n(ctx: Ctx, self: script.Peer) -> (int) {
    5
}

script.Peer.class.new(ctx: Ctx, self: script.Peer) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.Peer.n](self, op[direct script.Peer.var.n](ctx, self) @L1_0_1) @L1_0_2,
            values()
        )
    }
}

script.Peer.poke(ctx: Ctx, self: script.Peer, pinger: Object) -> (int) {
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @L2_0_1,
        op[load member.script.Peer.n](self) @L2_2_3
    )
}

script.Peer.extends.poke(ctx: Ctx, self: script.Peer, pinger: Object) -> (int) {
    op[direct script.Peer.poke](ctx, self, pinger) @ℓ
}

script.Peer.ping(ctx: Ctx, self: script.Peer, pinger: Object, other: Object) -> () {
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @L4_0_1,
        op[ask engine.call.Object.notification](other, 0, false) @L4_2_3
    )
}

script.Peer.extends.ping(ctx: Ctx, self: script.Peer, pinger: Object, other: Object) -> () {
    op[direct script.Peer.ping](ctx, self, pinger, other) @ℓ
}

script.Peer.watch(ctx: Ctx, self: script.Peer) -> () {
    seq(
        op[ask engine.call.Object.notification](op[load member.script.Peer.pinger](self) @L6_0_1, 77, false) @L6_0_2,
        seq(
            await(op[ask task.wait_signal.Node.ready](op[view Object](op[load member.script.Peer.src](self) @L6_2_3) @L6_2_4) @L6_2_5) @L6_2_6,
            values()
        )
    )
}

script.Peer.start_watch(ctx: Ctx, self: script.Peer, pinger: Object, src: Node) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.Peer.pinger](self, pinger) @L7_0_1,
            seq(
                op[swapIn member.script.Peer.src](self, src) @L7_0_2,
                op[ask task.detach](op[view Task](op[ask task.start.script.Peer.watch](ctx, self) @L7_0_3) @L7_0_4, self) @L7_0_5
            )
        )
    }
}

script.Peer.extends.start_watch(ctx: Ctx, self: script.Peer, pinger: Object, src: Node) -> () {
    op[direct script.Peer.start_watch](ctx, self, pinger, src) @ℓ
}

script.Peer.child(ctx: Ctx, self: script.Peer) -> () {
    seq(
        await(op[ask task.wait_signal.Node.ready](op[view Object](self) @L11_0_1) @L11_0_2) @L11_0_3,
        values()
    )
}

script.Peer.linger(ctx: Ctx, self: script.Peer) -> () {
    scope s_0 {
        let (c) = op[view Task](op[ask task.start.script.Peer.child](ctx, op[load member.script.Peer.mate](self) @L12_0_1) @L12_0_2) @L12_0_3 in
        seq(
            await(op[ask task.wait_signal.Resource.changed](op[load member.script.Peer.pinger](self) @L12_1_1) @L12_1_2) @L12_1_3,
            op[ask engine.call.Object.notification](op[load member.script.Peer.pinger](self) @L12_2_1, 77, false) @L12_2_3
        )
    }
}

script.Peer.start_linger(ctx: Ctx, self: script.Peer, pinger: Object, mate: script.Peer) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.Peer.pinger](self, pinger) @L13_0_1,
            seq(
                op[swapIn member.script.Peer.mate](self, mate) @L13_0_2,
                op[ask task.detach](op[view Task](op[ask task.start.script.Peer.linger](ctx, self) @L13_0_3) @L13_0_4, self) @L13_0_5
            )
        )
    }
}

script.Peer.extends.start_linger(ctx: Ctx, self: script.Peer, pinger: Object, mate: script.Peer) -> () {
    op[direct script.Peer.start_linger](ctx, self, pinger, mate) @ℓ
}

script.Peer.dive(ctx: Ctx, self: script.Peer, k: int, target: Object) -> () {
    case scope c_0 {
        op[eqInt](k, 0) @L9_0_1
    } {
        false() -> scope s_1 {
            op[direct script.Peer.dive](ctx, self, op[subInt](k, 1) @L9_2_3, target) @L9_2_4
        }
        true() -> scope s_0 {
            op[ask engine.call.Object.notification](target, 13, false) @L9_1_2
        }
    }
}

script.Peer.extends.dive(ctx: Ctx, self: script.Peer, k: int, target: Object) -> () {
    op[direct script.Peer.dive](ctx, self, k, target) @ℓ
}
