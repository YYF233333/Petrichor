type Object = class
type Node = class extends Object
type script.计数器 = class extends Node bound
type Task[R] = class
storage member.script.计数器.次数(script.计数器): int shared pre @rt.binding_live.script.计数器(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.计数器(script.计数器): bool ro shared empty BindingTerminated
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.计数器.var.次数(Ctx, script.计数器) -> (int) delta 1 { ok fault stop }
contract script.计数器.class.attach(Ctx, script.计数器) -> () ctx sync final { ok fault }
contract script.计数器.加一(Ctx, script.计数器, int) -> (int) delta 1 { ok fault stop }

script.计数器.var.次数(ctx: Ctx, self: script.计数器) -> (int) {
    0
}

script.计数器.class.attach(ctx: Ctx, self: script.计数器) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.计数器.次数](self, op[direct script.计数器.var.次数](ctx, self) @次数#init_0) @次数#init_0,
            values()
        )
    }
}

script.计数器.加一(ctx: Ctx, self: script.计数器, 步长_0: int) -> (int) {
    seq(
        scope s_0 {
            op[swapIn member.script.计数器.次数](self, op[addInt](op[load member.script.计数器.次数](self) @加一#func_2, 步长_0) @加一#func_1_0) @加一#func_1
        },
        return(scope s_1 {
            op[load member.script.计数器.次数](self) @加一#func_5
        })
    )
}
