type Object = class
type Node = class extends Object
type script.Ops = class extends Node bound
type Task[R] = class
storage rt.task_plan(Task): Reason ro shared
request rt.fail.IntDivByZero(Site) fails IntDivByZero { failed(Fault) fault }
contract script.Ops.class.attach(Ctx, script.Ops) -> () ctx sync final { ok fault }
contract script.Ops.arith(Ctx, script.Ops, int, int) -> (int) delta 1 { ok fault stop }
contract script.Ops.compare(Ctx, script.Ops, int, int) -> (bool) delta 1 { ok fault stop }

script.Ops.class.attach(ctx: Ctx, self: script.Ops) -> () {
    values()
}

script.Ops.arith(ctx: Ctx, self: script.Ops, a_0: int, b_0: int) -> (int) {
    let (x_0) = scope s_0 {
        op[subInt](op[addInt](op[negInt](a_0) @arith#func_3, op[mulInt](b_0, 2) @arith#func_5_0) @arith#func_2_0, op[modInt](op[divInt](a_0, b_0) @arith#func_8_0, 3) @arith#func_8_1) @arith#func_2_1
    } in
    let (y_0) = x_0 in
    return(scope s_1 {
        op[addInt](-9223372036854775808, y_0) @arith#func_16_0
    })
}

script.Ops.compare(ctx: Ctx, self: script.Ops, a_0: int, b_0: int) -> (bool) {
    let (gt_0) = scope s_0 {
        op[ltInt](b_0, a_0) @compare#func_2_0
    } in
    let (ge_0) = scope s_1 {
        let (t_0) = op[addInt](a_0, 1) @compare#func_7_0 in
        let (t_1) = op[mulInt](b_0, 2) @compare#func_10_0 in
        op[leInt](t_1, t_0) @compare#func_6_0
    } in
    let (ne_0) = scope s_2 {
        op[notBool](op[eqInt](a_0, b_0) @compare#func_14_0) @compare#func_14_0
    } in
    return(scope s_3 {
        case case gt_0 {
            false() -> false
            true() -> op[notBool](ge_0) @compare#func_21
        } {
            false() -> op[eqBool](ne_0, op[leInt](a_0, b_0) @compare#func_26_0) @compare#func_23_0
            true() -> true
        }
    })
}
