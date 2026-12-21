type Object = class
type Node = class extends Object
type script.Ops = class extends Node bound
type Task[R] = class
storage rt.task_plan(Task): Reason ro shared
request rt.fail.IntDivByZero(Site) fails IntDivByZero { failed(Fault) fault }
contract script.Ops.class.new(Ctx, script.Ops) -> () ctx sync final { ok fault }
contract script.Ops.arith(Ctx, script.Ops, int, int) -> (int) delta 1 { ok fault stop }
contract script.Ops.compare(Ctx, script.Ops, int, int) -> (bool) delta 1 { ok fault stop }

script.Ops.class.new(ctx: Ctx, self: script.Ops) -> () {
    values()
}

script.Ops.arith(ctx: Ctx, self: script.Ops, a_0: int, b_0: int) -> (int) {
    let (x_0) = scope s_0 {
        op[subInt](op[addInt](op[negInt](a_0) @L0_6_8, op[mulInt](b_0, 2) @L0_9_12) @L0_6_12, op[modInt](op[divInt](a_0, b_0) @L0_13_16, 3) @L0_13_18) @L0_6_18
    } in
    let (y_0) = x_0 in
    return(scope s_1 {
        op[addInt](-9223372036854775808, y_0) @L0_27_31
    })
}

script.Ops.compare(ctx: Ctx, self: script.Ops, a_0: int, b_0: int) -> (bool) {
    let (gt_0) = scope s_0 {
        op[ltInt](b_0, a_0) @L0_6_9
    } in
    let (ge_0) = scope s_1 {
        let (t_0) = op[addInt](a_0, 1) @L0_14_17 in
        let (t_1) = op[mulInt](b_0, 2) @L0_18_21 in
        op[leInt](t_1, t_0) @L0_14_21
    } in
    let (ne_0) = scope s_2 {
        op[notBool](op[eqInt](a_0, b_0) @L0_26_29) @L0_26_29
    } in
    return(scope s_3 {
        case case gt_0 {
            false() -> false
            true() -> op[notBool](ge_0) @L0_33_35
        } {
            false() -> op[eqBool](ne_0, op[leInt](a_0, b_0) @L0_39_42) @L0_36_43
            true() -> true
        }
    })
}
