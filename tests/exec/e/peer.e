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

script.Peer.init.n(ctx: Ctx, self: script.Peer) -> (int) {
    5
}

script.Peer.create(ctx: Ctx, self: script.Peer) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.Peer.n](self, op[direct script.Peer.init.n](ctx, self) @L1_4_5) @L1_0_5,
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

script.Peer.host.poke(ctx: Ctx, self: script.Peer, pinger: Object) -> (int) {
    op[direct script.Peer.poke](ctx, self, pinger) @L3_0_1
}

script.Peer.ping(ctx: Ctx, self: script.Peer, pinger: Object, other: Object) -> () {
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @L4_0_1,
        op[ask engine.call.Object.notification](other, 0, false) @L4_2_3
    )
}

script.Peer.host.ping(ctx: Ctx, self: script.Peer, pinger: Object, other: Object) -> () {
    op[direct script.Peer.ping](ctx, self, pinger, other) @L5_0_1
}

script.Peer.watch(ctx: Ctx, self: script.Peer, pinger: Object, src: Node) -> () {
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @L6_0_1,
        seq(
            await(op[ask task.wait_signal.Node.ready](op[view Object](src) @L6_2_3) @L6_2_3) @L6_2_4,
            values()
        )
    )
}

script.Peer.start_watch(ctx: Ctx, self: script.Peer, pinger: Object, src: Node) -> () {
    scope s_0 {
        op[ask task.detach](op[view Task](op[ask task.start.script.Peer.watch](ctx, self, pinger, src) @L7_0_3) @L7_0_3, self) @L7_0_7
    }
}

script.Peer.host.start_watch(ctx: Ctx, self: script.Peer, pinger: Object, src: Node) -> () {
    op[direct script.Peer.start_watch](ctx, self, pinger, src) @L8_0_1
}

script.Peer.child(ctx: Ctx, src: Object) -> () {
    seq(
        await(op[ask task.wait_signal.Node.ready](src) @L11_0_1) @L11_0_2,
        values()
    )
}

script.Peer.linger(ctx: Ctx, self: script.Peer, pinger: Object, src: Object) -> () {
    scope s_0 {
        let (c) = op[view Task](op[ask task.start.script.Peer.child](ctx, src) @L12_0_1) @L12_0_1 in
        seq(
            await(op[ask task.wait_signal.Resource.changed](pinger) @L12_1_2) @L12_1_3,
            op[ask engine.call.Object.notification](pinger, 77, false) @L12_2_3
        )
    }
}

script.Peer.start_linger(ctx: Ctx, self: script.Peer, pinger: Object, src: Object) -> () {
    scope s_0 {
        op[ask task.detach](op[view Task](op[ask task.start.script.Peer.linger](ctx, self, pinger, src) @L13_0_1) @L13_0_1, self) @L13_0_2
    }
}

script.Peer.host.start_linger(ctx: Ctx, self: script.Peer, pinger: Object, src: Object) -> () {
    op[direct script.Peer.start_linger](ctx, self, pinger, src) @L14_0_1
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

script.Peer.host.dive(ctx: Ctx, self: script.Peer, k: int, target: Object) -> () {
    op[direct script.Peer.dive](ctx, self, k, target) @L10_0_1
}
