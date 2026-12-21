type Object = class
type Node = class extends Object
type script.Members = class extends Node bound
type Task[R] = class
storage member.script.Members.alive(script.Members): bool shared pre @rt.binding_live.script.Members(#0) else BindingTerminated empty SlotEmpty
storage member.script.Members.hits(script.Members): int shared pre @rt.binding_live.script.Members(#0) else BindingTerminated empty SlotEmpty
storage member.script.Members.limit(script.Members): int shared pre @rt.binding_live.script.Members(#0) else BindingTerminated empty SlotEmpty
storage member.script.Members.peer(script.Members): script.Members shared pre @rt.binding_live.script.Members(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Members(script.Members): bool ro shared empty BindingTerminated
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Members.var.hits(Ctx, script.Members) -> (int) delta 1 { ok fault stop }
contract script.Members.var.alive(Ctx, script.Members) -> (bool) delta 1 { ok fault stop }
contract script.Members.class.new(Ctx, script.Members) -> () ctx sync final { ok fault }
contract script.Members.hit(Ctx, script.Members, int) -> (bool) delta 1 { ok fault stop }
contract script.Members.pass_on(Ctx, script.Members, int) -> (bool) delta 1 { ok fault stop }

script.Members.var.hits(ctx: Ctx, self: script.Members) -> (int) {
    0
}

script.Members.var.alive(ctx: Ctx, self: script.Members) -> (bool) {
    true
}

script.Members.class.new(ctx: Ctx, self: script.Members) -> () {
    seq(
        scope s_0 {
            op[swapIn member.script.Members.hits](self, op[direct script.Members.var.hits](ctx, self) @L0_0_1) @L0_0_1
        },
        seq(
            scope s_1 {
                op[swapIn member.script.Members.alive](self, op[direct script.Members.var.alive](ctx, self) @L1_0_1) @L1_0_1
            },
            scope s_2 {
                seq(
                    op[swapIn member.script.Members.limit](self, 0) @ℓ,
                    values()
                )
            }
        )
    )
}

script.Members.hit(ctx: Ctx, self: script.Members, damage_0: int) -> (bool) {
    seq(
        scope s_0 {
            op[swapIn member.script.Members.hits](self, op[addInt](op[load member.script.Members.hits](self) @L0_2_3, 1) @L0_2_5) @L0_2_5
        },
        seq(
            scope s_1 {
                op[swapIn member.script.Members.limit](self, op[subInt](op[load member.script.Members.limit](self) @L0_10_13, damage_0) @L0_10_15) @L0_6_15
            },
            seq(
                join {
                    next() = values()
                } in
                case scope c_0 {
                    op[leInt](op[load member.script.Members.limit](self) @L0_17_18, 0) @L0_17_20
                } {
                    false() -> jump next()
                    true() -> seq(
                        scope s_2 {
                            op[swapIn member.script.Members.alive](self, false) @L0_23_26
                        },
                        jump next()
                    )
                },
                return(scope s_3 {
                    op[load member.script.Members.alive](self) @L0_29_30
                })
            )
        )
    )
}

script.Members.pass_on(ctx: Ctx, self: script.Members, damage_0: int) -> (bool) {
    return(scope s_0 {
        let (t_0) = op[load member.script.Members.peer](self) @L0_3_4 in
        let (t_1) = op[addInt](damage_0, 1) @L0_7_10 in
        case op[load rt.binding_live.script.Members](t_0) @L0_3_11 {
            false() -> fail @L0_3_11 (op[ask rt.fail.BindingTerminated](L0_3_11) @L0_3_11)
            true() -> op[direct script.Members.hit](ctx, t_0, t_1) @L0_3_11
        }
    })
}
