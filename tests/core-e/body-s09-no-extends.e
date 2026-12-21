type Object = class
type RefCounted = class extends Object
type script.Plain = class extends RefCounted bound
type Task[R] = class
storage member.script.Plain.count(script.Plain): int shared pre @rt.binding_live.script.Plain(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Plain(script.Plain): bool ro shared empty BindingTerminated
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Plain.var.count(Ctx, script.Plain) -> (int) delta 1 { ok fault stop }
contract script.Plain.class.new(Ctx, script.Plain) -> () ctx sync final { ok fault }
contract script.Plain.bump(Ctx, script.Plain, int) -> (int) delta 1 { ok fault stop }
contract script.Plain.twice(Ctx, script.Plain) -> (int) delta 1 { ok fault stop }

script.Plain.var.count(ctx: Ctx, self: script.Plain) -> (int) {
    0
}

script.Plain.class.new(ctx: Ctx, self: script.Plain) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.Plain.count](self, op[direct script.Plain.var.count](ctx, self) @L0_0_1) @L0_0_1,
            values()
        )
    }
}

script.Plain.bump(ctx: Ctx, self: script.Plain, n_0: int) -> (int) {
    seq(
        scope s_0 {
            op[swapIn member.script.Plain.count](self, op[addInt](op[load member.script.Plain.count](self) @L0_2_3, n_0) @L0_2_5) @L0_2_5
        },
        return(scope s_1 {
            op[load member.script.Plain.count](self) @L0_7_8
        })
    )
}

script.Plain.twice(ctx: Ctx, self: script.Plain) -> (int) {
    seq(
        scope s_0 {
            case op[load rt.binding_live.script.Plain](self) @L0_2_6 {
                false() -> fail @L0_2_6 (op[ask rt.fail.BindingTerminated](L0_2_6) @L0_2_6)
                true() -> op[direct script.Plain.bump](ctx, self, 1) @L0_2_6
            }
        },
        return(scope s_1 {
            case op[load rt.binding_live.script.Plain](self) @L0_8_12 {
                false() -> fail @L0_8_12 (op[ask rt.fail.BindingTerminated](L0_8_12) @L0_8_12)
                true() -> op[direct script.Plain.bump](ctx, self, 1) @L0_8_12
            }
        })
    )
}
