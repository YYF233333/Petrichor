type Task[R] = class
type CanvasItem = class extends Node
type Node = class extends Object
type Node2D = class extends CanvasItem
type Object = class
type Timer = class extends Node
type script.Drift = class extends Node2D bound
storage member.script.Drift.speed(script.Drift): float shared pre @rt.binding_live.script.Drift(#0) else BindingTerminated empty SlotEmpty
storage member.script.Drift.home(script.Drift): Vector2 shared pre @rt.binding_live.script.Drift(#0) else BindingTerminated empty SlotEmpty
storage member.script.Drift.last(script.Drift): float shared pre @rt.binding_live.script.Drift(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Drift(script.Drift): bool ro shared empty BindingTerminated
storage rt.object_alive(Object): bool ro shared
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request engine.call.Node2D.set_rotation(Node2D, float) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok() }
request engine.call.Node2D.get_rotation(Node2D) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(float) }
request engine.call.Node2D.set_position(Node2D, Vector2) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok() }
request engine.call.Node2D.get_position(Node2D) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(Vector2) }
request engine.call.Timer.set_wait_time(Timer, float) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok() }
request engine.call.Timer.get_wait_time(Timer) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(float) }
request engine.call.Timer.set_one_shot(Timer, bool) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok() }
request engine.call.Timer.is_one_shot(Timer) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(bool) }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Drift.class.attach(Ctx, script.Drift) -> () ctx sync final { ok fault }
contract script.Drift._process(Ctx, script.Drift, float) -> () delta 1 { ok fault stop }
contract script.Drift.extends._process(Ctx, script.Drift, float) -> () ctx sync final { ok fault }
contract script.Drift.turn(Ctx, script.Drift, float) -> (float) delta 1 { ok fault stop }
contract script.Drift.extends.turn(Ctx, script.Drift, float) -> (float) ctx sync final { ok fault }
contract script.Drift.wait(Ctx, script.Drift, Timer, float) -> (float) delta 1 { ok fault stop }
contract script.Drift.extends.wait(Ctx, script.Drift, Timer, float) -> (float) ctx sync final { ok fault }
contract script.Drift.one_shot(Ctx, script.Drift, Timer, bool) -> (bool) delta 1 { ok fault stop }
contract script.Drift.extends.one_shot(Ctx, script.Drift, Timer, bool) -> (bool) ctx sync final { ok fault }
contract script.Drift.pace(Ctx, script.Drift) -> (float) delta 1 { ok fault stop }
contract script.Drift.extends.pace(Ctx, script.Drift) -> (float) ctx sync final { ok fault }
contract script.Drift.place(Ctx, script.Drift, Vector2) -> (Vector2) delta 1 { ok fault stop }
contract script.Drift.extends.place(Ctx, script.Drift, Vector2) -> (Vector2) ctx sync final { ok fault }
contract script.Drift.same(Ctx, script.Drift, float) -> (float) delta 1 { ok fault stop }
contract script.Drift.extends.same(Ctx, script.Drift, float) -> (float) ctx sync final { ok fault }

script.Drift.class.attach(ctx: Ctx, self: script.Drift) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.Drift.speed](self, 0x3ff8000000000000) @class#decl_1,
            seq(
                op[swapIn member.script.Drift.last](self, 0xbff0000000000000) @class#decl_2,
                values()
            )
        )
    }
}

script.Drift._process(ctx: Ctx, self: script.Drift, delta: float) -> () {
    seq(
        op[swapIn member.script.Drift.last](self, delta) @_process#func_1,
        op[ask engine.call.Node2D.set_rotation](op[view Node2D](self) @_process#func_2, delta) @_process#func_3
    )
}

script.Drift.extends._process(ctx: Ctx, self: script.Drift, delta: float) -> () {
    op[direct script.Drift._process](ctx, self, delta) @ℓ
}

script.Drift.turn(ctx: Ctx, self: script.Drift, radians: float) -> (float) {
    seq(
        op[ask engine.call.Node2D.set_rotation](op[view Node2D](self) @turn#func_1, radians) @turn#func_2,
        op[ask engine.call.Node2D.get_rotation](op[view Node2D](self) @turn#func_3) @turn#func_4
    )
}

script.Drift.extends.turn(ctx: Ctx, self: script.Drift, radians: float) -> (float) {
    op[direct script.Drift.turn](ctx, self, radians) @ℓ
}

script.Drift.wait(ctx: Ctx, self: script.Drift, timer: Timer, sec: float) -> (float) {
    seq(
        op[ask engine.call.Timer.set_wait_time](timer, sec) @wait#func_1,
        op[ask engine.call.Timer.get_wait_time](timer) @wait#func_2
    )
}

script.Drift.extends.wait(ctx: Ctx, self: script.Drift, timer: Timer, sec: float) -> (float) {
    op[direct script.Drift.wait](ctx, self, timer, sec) @ℓ
}

script.Drift.one_shot(ctx: Ctx, self: script.Drift, timer: Timer, on: bool) -> (bool) {
    seq(
        op[ask engine.call.Timer.set_one_shot](timer, on) @one_shot#func_1,
        op[ask engine.call.Timer.is_one_shot](timer) @one_shot#func_2
    )
}

script.Drift.extends.one_shot(ctx: Ctx, self: script.Drift, timer: Timer, on: bool) -> (bool) {
    op[direct script.Drift.one_shot](ctx, self, timer, on) @ℓ
}

script.Drift.same(ctx: Ctx, self: script.Drift, x: float) -> (float) {
    x
}

script.Drift.extends.same(ctx: Ctx, self: script.Drift, x: float) -> (float) {
    op[direct script.Drift.same](ctx, self, x) @ℓ
}

script.Drift.pace(ctx: Ctx, self: script.Drift) -> (float) {
    op[load member.script.Drift.speed](self) @pace#func_1
}

script.Drift.extends.pace(ctx: Ctx, self: script.Drift) -> (float) {
    op[direct script.Drift.pace](ctx, self) @ℓ
}

script.Drift.place(ctx: Ctx, self: script.Drift, to: Vector2) -> (Vector2) {
    seq(
        op[swapIn member.script.Drift.home](self, to) @place#func_1,
        seq(
            op[ask engine.call.Node2D.set_position](op[view Node2D](self) @place#func_2, to) @place#func_3,
            op[ask engine.call.Node2D.get_position](op[view Node2D](self) @place#func_4) @place#func_5
        )
    )
}

script.Drift.extends.place(ctx: Ctx, self: script.Drift, to: Vector2) -> (Vector2) {
    op[direct script.Drift.place](ctx, self, to) @ℓ
}
