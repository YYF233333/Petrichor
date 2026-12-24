type Object = class
type Node = class extends Object
type script.Controls = class extends Node bound
type Task[R] = class
storage rt.task_plan(Task): Reason ro shared
request rt.fail.IntDivByZero(Site) fails IntDivByZero { failed(Fault) fault }
contract script.Controls.class.attach(Ctx, script.Controls) -> () ctx sync final { ok fault }
contract script.Controls.classify(Ctx, script.Controls, int) -> (int) delta 1 { ok fault stop }
contract script.Controls.count_down(Ctx, script.Controls, int) -> (int) delta 1 { ok fault stop }
contract script.Controls.grid(Ctx, script.Controls, int, int) -> (int) delta 1 { ok fault stop }

script.Controls.class.attach(ctx: Ctx, self: script.Controls) -> () {
    values()
}

script.Controls.classify(ctx: Ctx, self: script.Controls, n_0: int) -> (int) {
    let (kind_0) = 0 in
    let (n_2, kind_3) = join {
        next(n_1: int, kind_2: int) = values(n_1, kind_2)
    } in
    case scope c_0 {
        op[ltInt](n_0, 0) @classify#func_5_0
    } {
        false() -> case scope c_1 {
            op[eqInt](n_0, 0) @classify#func_14_0
        } {
            false() -> let (kind_1) = 1 in
            jump next(scope s_0 {
                op[mulInt](n_0, kind_1) @classify#func_27_0
            }, kind_1)
            true() -> return(0)
        }
        true() -> jump next(n_0, -1)
    } in
    return(scope s_1 {
        op[addInt](kind_3, n_2) @classify#func_31_0
    })
}

script.Controls.count_down(ctx: Ctx, self: script.Controls, n_0: int) -> (int) {
    let (total_0) = 0 in
    let (total_4) = join {
        head(n_1: int, total_1: int) = case scope c_0 {
            op[ltInt](0, n_1) @count_down#func_4_0
        } {
            false() -> values(total_1)
            true() -> scope b_0 {
                let (step_0) = scope s_0 {
                    op[modInt](n_1, 2) @count_down#func_9_0
                } in
                let (total_3) = join {
                    next(total_2: int) = values(total_2)
                } in
                case scope c_1 {
                    op[eqInt](step_0, 0) @count_down#func_14_0
                } {
                    false() -> jump next(total_1)
                    true() -> jump next(scope s_1 {
                        op[addInt](total_1, n_1) @count_down#func_18_0
                    })
                } in
                jump head(scope s_2 {
                    op[subInt](n_1, 1) @count_down#func_21_0
                }, total_3)
            }
        }
    } in
    jump head(n_0, total_0) in
    return(total_4)
}

script.Controls.grid(ctx: Ctx, self: script.Controls, rows_0: int, columns_0: int) -> (int) {
    let (cells_0) = 0 in
    let (r_0) = 0 in
    let (cells_4) = join {
        head(cells_1: int, r_1: int) = case scope c_0 {
            op[ltInt](r_1, rows_0) @grid#func_6_0
        } {
            false() -> values(cells_1)
            true() -> scope b_0 {
                let (c_0) = 0 in
                let (cells_3) = join {
                    head_1(cells_2: int, c_1: int) = case scope c_1 {
                        op[ltInt](c_1, columns_0) @grid#func_13_0
                    } {
                        false() -> values(cells_2)
                        true() -> jump head_1(scope s_0 {
                            op[addInt](cells_2, 1) @grid#func_17_0
                        }, scope s_1 {
                            op[addInt](c_1, 1) @grid#func_20_0
                        })
                    }
                } in
                jump head_1(cells_1, c_0) in
                jump head(cells_3, scope s_2 {
                    op[addInt](r_1, 1) @grid#func_23_0
                })
            }
        }
    } in
    jump head(cells_0, r_0) in
    return(cells_4)
}
