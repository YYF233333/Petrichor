type Object = class
type Node = class extends Object
type script.Flow = class extends Node bound
type Task[R] = class
storage member.script.Flow.count(script.Flow): int shared pre @rt.binding_live.script.Flow(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Flow(script.Flow): bool ro shared empty BindingTerminated
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Flow.var.count(Ctx, script.Flow) -> (int) delta 1 { ok fault stop }
contract script.Flow.class.new(Ctx, script.Flow) -> () ctx sync final { ok fault }
contract script.Flow.bump(Ctx, script.Flow) -> (int) delta 1 { ok fault stop }
contract script.Flow.add(Ctx, script.Flow) -> (int) delta 1 { ok fault stop }
contract script.Flow.chain(Ctx, script.Flow, int) -> (int) delta 1 { ok fault stop }
contract script.Flow.branch(Ctx, script.Flow, bool) -> (int) delta 1 { ok fault stop }
contract script.Flow.early(Ctx, script.Flow, int) -> (int) delta 1 { ok fault stop }
contract script.Flow.pick(Ctx, script.Flow, int) -> (int) delta 1 { ok fault stop }
contract script.Flow.forever(Ctx, script.Flow) -> (int) delta 1 { ok fault stop }
contract script.Flow.always(Ctx, script.Flow, int) -> (int) delta 1 { ok fault stop }
contract script.Flow.never(Ctx, script.Flow, int) -> (int) delta 1 { ok fault stop }
contract script.Flow.short_or(Ctx, script.Flow) -> (int) delta 1 { ok fault stop }
contract script.Flow.short_and(Ctx, script.Flow) -> (int) delta 1 { ok fault stop }

script.Flow.var.count(ctx: Ctx, self: script.Flow) -> (int) {
    0
}

script.Flow.class.new(ctx: Ctx, self: script.Flow) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.Flow.count](self, op[direct script.Flow.var.count](ctx, self) @L0_0_1) @L0_0_1,
            values()
        )
    }
}

script.Flow.bump(ctx: Ctx, self: script.Flow) -> (int) {
    seq(
        scope s_0 {
            op[swapIn member.script.Flow.count](self, 10) @L0_2_5
        },
        return(1)
    )
}

script.Flow.add(ctx: Ctx, self: script.Flow) -> (int) {
    seq(
        scope s_0 {
            let (t_0) = case op[load rt.binding_live.script.Flow](self) @L0_4_7 {
                false() -> fail @L0_4_7 (op[ask rt.fail.BindingTerminated](L0_4_7) @L0_4_7)
                true() -> op[direct script.Flow.bump](ctx, self) @L0_4_7
            } in
            op[swapIn member.script.Flow.count](self, op[addInt](op[load member.script.Flow.count](self) @L0_2_3, t_0) @L0_2_7) @L0_2_7
        },
        return(scope s_1 {
            op[load member.script.Flow.count](self) @L0_9_10
        })
    )
}

script.Flow.chain(ctx: Ctx, self: script.Flow, n_0: int) -> (int) {
    let (a_0) = 0 in
    let (b_0) = 0 in
    let (a_3, b_2) = join {
        head(n_1: int, a_1: int, b_1: int) = case scope c_0 {
            op[ltInt](0, n_1) @L0_15_18
        } {
            false() -> values(a_1, b_1)
            true() -> let (n_2) = scope s_0 {
                op[subInt](n_1, 1) @L0_21_24
            } in
            let (a_2) = scope s_1 {
                op[addInt](n_2, 1) @L0_27_30
            } in
            jump head(n_2, a_2, scope s_2 {
                op[mulInt](a_2, 2) @L0_33_36
            })
        }
    } in
    jump head(n_0, a_0, b_0) in
    return(scope s_3 {
        op[addInt](a_3, b_2) @L0_39_42
    })
}

script.Flow.branch(ctx: Ctx, self: script.Flow, c_0: bool) -> (int) {
    let (x_0) = 0 in
    let (y_0) = 0 in
    let (x_3, y_2) = join {
        next(x_2: int, y_1: int) = values(x_2, y_1)
    } in
    case scope c_0 {
        c_0
    } {
        false() -> jump next(x_0, y_0)
        true() -> let (x_1) = 1 in
        jump next(x_1, scope s_0 {
            op[addInt](x_1, 1) @L0_25_28
        })
    } in
    return(scope s_1 {
        op[addInt](x_3, y_2) @L0_31_34
    })
}

script.Flow.early(ctx: Ctx, self: script.Flow, a_0: int) -> (int) {
    case scope c_0 {
        op[ltInt](0, a_0) @L0_3_6
    } {
        false() -> return(2)
        true() -> return(1)
    }
}

script.Flow.pick(ctx: Ctx, self: script.Flow, a_0: int) -> (int) {
    case scope c_0 {
        op[ltInt](0, a_0) @L0_3_6
    } {
        false() -> return(2)
        true() -> return(1)
    }
}

script.Flow.forever(ctx: Ctx, self: script.Flow) -> (int) {
    join {
        head() = jump head()
    } in
    jump head()
}

script.Flow.always(ctx: Ctx, self: script.Flow, n_0: int) -> (int) {
    return(n_0)
}

script.Flow.never(ctx: Ctx, self: script.Flow, n_0: int) -> (int) {
    return(n_0)
}

script.Flow.short_or(ctx: Ctx, self: script.Flow) -> (int) {
    join {
        head() = jump head()
    } in
    jump head()
}

script.Flow.short_and(ctx: Ctx, self: script.Flow) -> (int) {
    join {
        head() = jump head()
    } in
    jump head()
}
