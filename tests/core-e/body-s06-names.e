type Object = class
type Node = class extends Object
type script.in.res_3a_2f_2ftest_2epet = class extends Node bound
type Task[R] = class
storage member.script.in.res_3a_2f_2ftest_2epet.new(script.in.res_3a_2f_2ftest_2epet): int shared pre @rt.binding_live.script.in.res_3a_2f_2ftest_2epet(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.in.res_3a_2f_2ftest_2epet(script.in.res_3a_2f_2ftest_2epet): bool ro shared empty BindingTerminated
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.in.res_3a_2f_2ftest_2epet.var.new(Ctx, script.in.res_3a_2f_2ftest_2epet) -> (int) delta 1 { ok fault stop }
contract script.in.res_3a_2f_2ftest_2epet.class.new(Ctx, script.in.res_3a_2f_2ftest_2epet) -> () ctx sync final { ok fault }
contract script.in.res_3a_2f_2ftest_2epet.create(Ctx, script.in.res_3a_2f_2ftest_2epet) -> (int) delta 1 { ok fault stop }
contract script.in.res_3a_2f_2ftest_2epet._ready(Ctx, script.in.res_3a_2f_2ftest_2epet) -> () delta 1 { ok fault stop }
contract script.in.res_3a_2f_2ftest_2epet.words(Ctx, script.in.res_3a_2f_2ftest_2epet, int, int, int, int, int, int, int, int, int, int) -> (int) delta 1 { ok fault stop }
contract script.in.res_3a_2f_2ftest_2epet.extends._ready(Ctx, script.in.res_3a_2f_2ftest_2epet) -> () ctx sync final { ok fault }

script.in.res_3a_2f_2ftest_2epet.var.new(ctx: Ctx, self: script.in.res_3a_2f_2ftest_2epet) -> (int) {
    1
}

script.in.res_3a_2f_2ftest_2epet.class.new(ctx: Ctx, self: script.in.res_3a_2f_2ftest_2epet) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.in.res_3a_2f_2ftest_2epet.new](self, op[direct script.in.res_3a_2f_2ftest_2epet.var.new](ctx, self) @L0_0_1) @L0_0_1,
            values()
        )
    }
}

script.in.res_3a_2f_2ftest_2epet.create(ctx: Ctx, self: script.in.res_3a_2f_2ftest_2epet) -> (int) {
    let (vL0_1_0) = scope s_0 {
        op[load member.script.in.res_3a_2f_2ftest_2epet.new](self) @L0_6_7
    } in
    let (t_0) = scope s_1 {
        op[addInt](vL0_1_0, 1) @L0_12_15
    } in
    return(t_0)
}

script.in.res_3a_2f_2ftest_2epet._ready(ctx: Ctx, self: script.in.res_3a_2f_2ftest_2epet) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.in.res_3a_2f_2ftest_2epet.new](self, case op[load rt.binding_live.script.in.res_3a_2f_2ftest_2epet](self) @L0_4_7 {
                false() -> fail @L0_4_7 (op[ask rt.fail.BindingTerminated](L0_4_7) @L0_4_7)
                true() -> op[direct script.in.res_3a_2f_2ftest_2epet.create](ctx, self) @L0_4_7
            }) @L0_2_7,
            values()
        )
    }
}

script.in.res_3a_2f_2ftest_2epet.words(ctx: Ctx, self: script.in.res_3a_2f_2ftest_2epet, seq_0: int, values_0: int, scope_0: int, op_0: int, join_0: int, case_0: int, let_0: int, fail_0: int, jump_0: int, ctx_0: int) -> (int) {
    return(scope s_0 {
        op[addInt](op[addInt](op[addInt](op[addInt](op[addInt](op[addInt](op[addInt](op[addInt](op[addInt](seq_0, values_0) @L0_3_6, scope_0) @L0_3_8, op_0) @L0_3_10, join_0) @L0_3_12, case_0) @L0_3_14, let_0) @L0_3_16, fail_0) @L0_3_18, jump_0) @L0_3_20, ctx_0) @L0_3_22
    })
}

script.in.res_3a_2f_2ftest_2epet.extends._ready(ctx: Ctx, self: script.in.res_3a_2f_2ftest_2epet) -> () {
    op[direct script.in.res_3a_2f_2ftest_2epet._ready](ctx, self) @ℓ
}
