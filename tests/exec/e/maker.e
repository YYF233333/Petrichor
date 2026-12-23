type CanvasItem = class extends Node
type Control = class extends CanvasItem
type Node = class extends Object
type Object = class
type Range = class extends Control
type script.Maker = class extends Node bound
type Task[R] = class
storage member.script.Maker.n(script.Maker): int shared pre @rt.binding_live.script.Maker(#0) else BindingTerminated empty SlotEmpty
storage member.script.Maker.heard(script.Maker): float shared pre @rt.binding_live.script.Maker(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Maker(script.Maker): bool ro shared empty BindingTerminated
storage rt.object_alive(Object): bool ro shared
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SignalSourceGone(Site) fails SignalSourceGone { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request object.new[script.Maker](Type[script.Maker]) yields { made(script.Maker) failed(Fault) fault }
request task.start.script.Maker.listen(Ctx, script.Maker) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.detach(Task, script.Maker) borrow [0, 1] { done() failed(Fault) fault }
request task.release(Task) take [0] yields releases { done() }
request task.wait_signal.Range.value_changed(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[float]) failed(Fault) fault }
storage member.script.Maker.bar(script.Maker): Range shared pre @rt.binding_live.script.Maker(#0) else BindingTerminated empty SlotEmpty
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Maker.class.var(Ctx, script.Maker) -> () delta 0 { ok fault stop }
contract script.Maker.class.attach(Ctx, script.Maker) -> () ctx sync final { ok fault }
contract script.Maker.class.new(Ctx) -> (script.Maker) delta 0 { ok fault stop }
contract script.Maker.another(Ctx, script.Maker, int) -> (script.Maker) delta 1 { ok fault stop }
contract script.Maker.extends.another(Ctx, script.Maker, int) -> (script.Maker) ctx sync final { ok fault }
contract script.Maker.listen(Ctx, script.Maker) -> () ctx run final { ok fault stop }
contract script.Maker.start_listen(Ctx, script.Maker, Range) -> () delta 1 { ok fault stop }
contract script.Maker.extends.start_listen(Ctx, script.Maker, Range) -> () ctx sync final { ok fault }

script.Maker.class.var(ctx: Ctx, self: script.Maker) -> () {
    seq(
        op[swapIn member.script.Maker.n](self, 5) @class#decl_1,
        seq(
            op[swapIn member.script.Maker.heard](self, 0x0000000000000000) @class#decl_2,
            values()
        )
    )
}

script.Maker.class.attach(ctx: Ctx, self: script.Maker) -> () {
    op[direct script.Maker.class.var](ctx, self) @ℓ
}

script.Maker.class.new(ctx: Ctx) -> (script.Maker) {
    let (made) = op[ask object.new[script.Maker]](op[type script.Maker]() @ℓ) @ℓ in
    seq(
        op[direct script.Maker.class.var](ctx, made) @ℓ,
        return(made)
    )
}

script.Maker.another(ctx: Ctx, self: script.Maker, n: int) -> (script.Maker) {
    let (made) = op[direct script.Maker.class.new](ctx) @another#func_1 in
    seq(
        op[swapIn member.script.Maker.n](made, n) @another#func_2,
        return(made)
    )
}

script.Maker.extends.another(ctx: Ctx, self: script.Maker, n: int) -> (script.Maker) {
    op[direct script.Maker.another](ctx, self, n) @ℓ
}

script.Maker.listen(ctx: Ctx, self: script.Maker) -> () {
    let (x) = await(op[ask task.wait_signal.Range.value_changed](op[view Object](op[load member.script.Maker.bar](self) @listen#func_1) @listen#func_2) @listen#func_3) @listen#func_4 in
    seq(
        op[swapIn member.script.Maker.heard](self, x) @listen#func_5,
        values()
    )
}

script.Maker.start_listen(ctx: Ctx, self: script.Maker, bar: Range) -> () {
    seq(
        op[swapIn member.script.Maker.bar](self, bar) @start_listen#func_1,
        op[ask task.detach](op[view Task](op[ask task.start.script.Maker.listen](ctx, self) @start_listen#func_2) @start_listen#func_3, self) @start_listen#func_4
    )
}

script.Maker.extends.start_listen(ctx: Ctx, self: script.Maker, bar: Range) -> () {
    op[direct script.Maker.start_listen](ctx, self, bar) @ℓ
}
