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

script.Rebind.var.n(ctx: Ctx, self: script.Rebind) -> (int) {
    5
}

script.Rebind.class.attach(ctx: Ctx, self: script.Rebind) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.Rebind.n](self, op[direct script.Rebind.var.n](ctx, self) @class#decl_1) @class#decl_1,
            values()
        )
    }
}

script.Rebind.read_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> (int) {
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @read_after#func_1,
        op[load member.script.Rebind.n](other) @read_after#func_2
    )
}

script.Rebind.extends.read_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> (int) {
    op[direct script.Rebind.read_after](ctx, self, pinger, other) @ℓ
}

script.Rebind.write_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> () {
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @write_after#func_1,
        seq(
            op[swapIn member.script.Rebind.n](other, 42) @write_after#func_2,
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
        op[ask engine.call.Object.notification](pinger, 77, false) @call_after#func_1,
        case op[load rt.binding_live.script.Rebind](other) @call_after#func_2 {
            false() -> fail @call_after#func_2 (op[ask rt.fail.BindingTerminated](call_after#func_2) @call_after#func_2)
            true() -> op[direct script.Rebind.one](ctx, other) @call_after#func_2
        }
    )
}

script.Rebind.extends.call_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> (int) {
    op[direct script.Rebind.call_after](ctx, self, pinger, other) @ℓ
}

script.Rebind.mark(ctx: Ctx, self: script.Rebind) -> () {
    seq(
        op[swapIn member.script.Rebind.n](self, 99) @mark#func_1,
        values()
    )
}

script.Rebind.start_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> () {
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @start_after#func_1,
        op[ask task.detach](op[view Task](op[ask task.start.script.Rebind.mark](ctx, other) @start_after#func_2) @start_after#func_3, self) @start_after#func_4
    )
}

script.Rebind.extends.start_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> () {
    op[direct script.Rebind.start_after](ctx, self, pinger, other) @ℓ
}

script.Rebind.detach_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> () {
    let (t) = op[view Task](op[ask task.start.script.Rebind.mark](ctx, self) @detach_after#func_1) @detach_after#func_2 in
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @detach_after#func_3,
        op[ask task.detach](t, other) @detach_after#func_4
    )
}

script.Rebind.extends.detach_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> () {
    op[direct script.Rebind.detach_after](ctx, self, pinger, other) @ℓ
}

script.Rebind.peek(ctx: Ctx, self: script.Rebind, pinger: Object) -> (int) {
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @peek#func_1,
        let (inside) = op[ask engine.call.Node.is_inside_tree](op[view Node](self) @peek#func_2) @peek#func_3 in
        op[load member.script.Rebind.n](self) @peek#func_4
    )
}

script.Rebind.peek_other(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> (int) {
    case op[load rt.binding_live.script.Rebind](other) @peek_other#func_1 {
        false() -> fail @peek_other#func_1 (op[ask rt.fail.BindingTerminated](peek_other#func_1) @peek_other#func_1)
        true() -> op[direct script.Rebind.peek](ctx, other, pinger) @peek_other#func_1
    }
}

script.Rebind.extends.peek_other(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> (int) {
    op[direct script.Rebind.peek_other](ctx, self, pinger, other) @ℓ
}

script.Rebind.mate_after(ctx: Ctx, self: script.Rebind, pinger: Object) -> (int) {
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @mate_after#func_1,
        op[load member.script.Rebind.n](op[load member.script.Rebind.mate](self) @mate_after#func_2) @mate_after#func_3
    )
}

script.Rebind.extends.mate_after(ctx: Ctx, self: script.Rebind, pinger: Object) -> (int) {
    op[direct script.Rebind.mate_after](ctx, self, pinger) @ℓ
}

script.Rebind.give_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> (script.Rebind) {
    seq(
        op[ask engine.call.Object.notification](pinger, 77, false) @give_after#func_1,
        other
    )
}

script.Rebind.extends.give_after(ctx: Ctx, self: script.Rebind, pinger: Object, other: script.Rebind) -> (script.Rebind) {
    op[direct script.Rebind.give_after](ctx, self, pinger, other) @ℓ
}

script.Rebind.read_now(ctx: Ctx, self: script.Rebind, other: script.Rebind) -> (int) {
    op[load member.script.Rebind.n](other) @read_now#func_1
}

script.Rebind.extends.read_now(ctx: Ctx, self: script.Rebind, other: script.Rebind) -> (int) {
    op[direct script.Rebind.read_now](ctx, self, other) @ℓ
}

script.Rebind.linger(ctx: Ctx, self: script.Rebind) -> () {
    seq(
        await(op[ask task.wait_signal.Node.renamed](op[view Object](self) @linger#func_1) @linger#func_2) @linger#func_3,
        seq(
            op[swapIn member.script.Rebind.n](self, 77) @linger#func_4,
            values()
        )
    )
}

script.Rebind.start_linger(ctx: Ctx, self: script.Rebind, other: script.Rebind) -> () {
    op[ask task.detach](op[view Task](op[ask task.start.script.Rebind.linger](ctx, other) @start_linger#func_1) @start_linger#func_2, other) @start_linger#func_3
}

script.Rebind.extends.start_linger(ctx: Ctx, self: script.Rebind, other: script.Rebind) -> () {
    op[direct script.Rebind.start_linger](ctx, self, other) @ℓ
}
