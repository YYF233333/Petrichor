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
contract script.Plain.var.count(Ctx, Unowned[script.Plain]) -> (int) delta 1 { ok fault stop }
contract script.Plain.class.attach(Ctx, Unowned[script.Plain]) -> () ctx sync final { ok fault }
contract script.Plain.bump(Ctx, Unowned[script.Plain], int) -> (int) delta 1 { ok fault stop }
contract script.Plain.twice(Ctx, Unowned[script.Plain]) -> (int) delta 1 { ok fault stop }

script.Plain.var.count(ctx: Ctx, self: Unowned[script.Plain]) -> (int) {
    0
}

script.Plain.class.attach(ctx: Ctx, self: Unowned[script.Plain]) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.Plain.count](self, op[direct script.Plain.var.count](ctx, self) @count#init_0) @count#init_0,
            values()
        )
    }
}

script.Plain.bump(ctx: Ctx, self: Unowned[script.Plain], n_0: int) -> (int) {
    seq(
        scope s_0 {
            op[swapIn member.script.Plain.count](self, op[addInt](op[load member.script.Plain.count](self) @bump#func_2, n_0) @bump#func_1_0) @bump#func_1
        },
        return(scope s_1 {
            op[load member.script.Plain.count](self) @bump#func_5
        })
    )
}

script.Plain.twice(ctx: Ctx, self: Unowned[script.Plain]) -> (int) {
    seq(
        scope s_0 {
            case op[load rt.binding_live.script.Plain](self) @twice#func_4 {
                false() -> fail @twice#func_4 (op[ask rt.fail.BindingTerminated](twice#func_4) @twice#func_4)
                true() -> op[direct script.Plain.bump](ctx, self, 1) @twice#func_4
            }
        },
        return(scope s_1 {
            case op[load rt.binding_live.script.Plain](self) @twice#func_9 {
                false() -> fail @twice#func_9 (op[ask rt.fail.BindingTerminated](twice#func_9) @twice#func_9)
                true() -> op[direct script.Plain.bump](ctx, self, 1) @twice#func_9
            }
        })
    )
}
