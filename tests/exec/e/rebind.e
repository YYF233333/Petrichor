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

script.Rebind.var.n(ctx: Ctx, self: script.Rebind) -> (int) {
    5
}

script.Rebind.class.new(ctx: Ctx, self: script.Rebind) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.Rebind.n](self, op[direct script.Rebind.var.n](ctx, self) @L0_0_1) @L0_0_1,
            values()
        )
    }
}

script.Rebind.read_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> (int) {
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @L1_0_1,
        op[load member.script.Rebind.n](other) @L1_0_2
    )
}

script.Rebind.extends.read_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> (int) {
    op[direct script.Rebind.read_after](ctx, self, pinger, other) @ℓ
}

script.Rebind.write_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> () {
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @L2_0_1,
        seq(
            op[swapIn member.script.Rebind.n](other, 42) @L2_0_2,
            values()
        )
    )
}

script.Rebind.extends.write_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> () {
    op[direct script.Rebind.write_after](ctx, self, pinger, other) @ℓ
}

script.Rebind.one(ctx: Ctx, self: script.Rebind) -> (int) {
    1
}

script.Rebind.call_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> (int) {
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @L3_0_1,
        case op[load rt.binding_live.script.Rebind](other) @L3_0_2 {
            false() -> fail @L3_0_2 (op[ask rt.fail.BindingTerminated](L3_0_2) @L3_0_2)
            true() -> op[direct script.Rebind.one](ctx, other) @L3_0_2
        }
    )
}

script.Rebind.extends.call_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> (int) {
    op[direct script.Rebind.call_after](ctx, self, pinger, other) @ℓ
}

script.Rebind.mark(ctx: Ctx, self: script.Rebind) -> () {
    seq(
        op[swapIn member.script.Rebind.n](self, 99) @L4_0_1,
        values()
    )
}

script.Rebind.start_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> () {
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @L5_0_1,
        op[ask task.detach](op[view Task](op[ask task.start.script.Rebind.mark](ctx, other) @L5_0_2) @L5_0_3, self) @L5_0_4
    )
}

script.Rebind.extends.start_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> () {
    op[direct script.Rebind.start_after](ctx, self, pinger, other) @ℓ
}

script.Rebind.detach_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> () {
    let (t) = op[view Task](op[ask task.start.script.Rebind.mark](ctx, self) @L6_0_1) @L6_0_2 in
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @L6_0_3,
        op[ask task.detach](t, other) @L6_0_4
    )
}

script.Rebind.extends.detach_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> () {
    op[direct script.Rebind.detach_after](ctx, self, pinger, other) @ℓ
}

script.Rebind.peek(ctx: Ctx, self: script.Rebind, pinger: Object) -> (int) {
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @L7_0_1,
        let (inside) = op[ask engine.call.Node.is_inside_tree](op[view Node](self) @L7_0_2) @L7_0_3 in
        op[load member.script.Rebind.n](self) @L7_0_4
    )
}

script.Rebind.peek_other(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> (int) {
    case op[load rt.binding_live.script.Rebind](other) @L8_0_1 {
        false() -> fail @L8_0_1 (op[ask rt.fail.BindingTerminated](L8_0_1) @L8_0_1)
        true() -> op[direct script.Rebind.peek](ctx, other, pinger) @L8_0_1
    }
}

script.Rebind.extends.peek_other(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> (int) {
    op[direct script.Rebind.peek_other](ctx, self, pinger, other) @ℓ
}

script.Rebind.mate_after(ctx: Ctx, self: script.Rebind, pinger: Object) -> (int) {
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @L9_0_2,
        op[load member.script.Rebind.n](op[load member.script.Rebind.mate](self) @L9_0_3) @L9_0_4
    )
}

script.Rebind.extends.mate_after(ctx: Ctx, self: script.Rebind, pinger: Object) -> (int) {
    op[direct script.Rebind.mate_after](ctx, self, pinger) @ℓ
}

script.Rebind.give_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> (script.Rebind) {
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @L10_0_1,
        other
    )
}

script.Rebind.extends.give_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> (script.Rebind) {
    op[direct script.Rebind.give_after](ctx, self, pinger, other) @ℓ
}

script.Rebind.read_now(ctx: Ctx, self: script.Rebind, other: script.Rebind) -> (int) {
    op[load member.script.Rebind.n](other) @L11_0_1
}

script.Rebind.extends.read_now(ctx: Ctx, self: script.Rebind, other: script.Rebind) -> (int) {
    op[direct script.Rebind.read_now](ctx, self, other) @ℓ
}

script.Rebind.linger(ctx: Ctx, self: script.Rebind) -> () {
    seq(
        await(op[ask task.wait_signal.Node.renamed](op[view Object](self) @L12_0_1) @L12_0_2) @L12_0_3,
        seq(
            op[swapIn member.script.Rebind.n](self, 77) @L12_0_4,
            values()
        )
    )
}

script.Rebind.start_linger(ctx: Ctx, self: script.Rebind, other: script.Rebind) -> () {
    op[ask task.detach](op[view Task](op[ask task.start.script.Rebind.linger](ctx, other) @L13_0_1) @L13_0_2, other) @L13_0_3
}

script.Rebind.extends.start_linger(ctx: Ctx, self: script.Rebind, other: script.Rebind) -> () {
    op[direct script.Rebind.start_linger](ctx, self, other) @ℓ
}
