type Object = class
type Node = class extends Object
type script.in.res_3a_2f_2ftest_2epet = class extends Node
type Task[R] = class
storage member.script.in.res_3a_2f_2ftest_2epet.new(script.in.res_3a_2f_2ftest_2epet): int shared pre @rt.binding_live(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live(Object): bool ro shared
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
            op[swapIn member.script.in.res_3a_2f_2ftest_2epet.new](self, op[direct script.in.res_3a_2f_2ftest_2epet.create](ctx, self) @L0_4_7) @L0_2_7,
            values()
        )
    }
}

script.in.res_3a_2f_2ftest_2epet.extends._ready(ctx: Ctx, self: script.in.res_3a_2f_2ftest_2epet) -> () {
    op[direct script.in.res_3a_2f_2ftest_2epet._ready](ctx, self) @ℓ
}
