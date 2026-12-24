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
block script.Controls.classify out1 uses [ctx_0, self_1, n_0_2]
block script.Controls.classify next_2 uses [ctx_0, self_1, n_0_2]
block script.Controls.classify false4 uses [ctx_0, self_1, n_0_2]
block script.Controls.classify false6 uses [ctx_0, self_1, n_0_2]
block script.Controls.classify true7 uses [ctx_0, self_1, n_0_2]
block script.Controls.classify halt8 uses [ctx_0] facts [isRun(ctx_0)]
block script.Controls.classify go9 uses [ctx_0, self_1, n_0_2]
block script.Controls.classify chk10 uses [ctx_0, self_1, n_0_2] facts [isRun(ctx_0)]
block script.Controls.classify true11 uses [ctx_0, self_1, n_0_2]
block script.Controls.classify halt12 uses [ctx_0] facts [isRun(ctx_0)]
block script.Controls.classify go13 uses [ctx_0, self_1, n_0_2, r_14, r_15, t_16]
block script.Controls.classify chk14 uses [ctx_0, self_1, n_0_2, r_14, r_15, t_16] facts [isRun(ctx_0)]
block script.Controls.count_down out1 uses [ctx_0, self_1, n_0_2]
block script.Controls.count_down head_2 uses [ctx_0, self_1, n_0_2]
block script.Controls.count_down out3 uses [ctx_0, self_1, n_0_2, n_1_3, total_1_4]
block script.Controls.count_down false4 uses [ctx_0, self_1, n_0_2, n_1_3, total_1_4]
block script.Controls.count_down true5 uses [ctx_0, self_1, n_0_2, n_1_3, total_1_4]
block script.Controls.count_down out6 uses [ctx_0, self_1, n_0_2, n_1_3, total_1_4, t_6]
block script.Controls.count_down next_7 uses [ctx_0, self_1, n_0_2, n_1_3, total_1_4, t_6]
block script.Controls.count_down false9 uses [ctx_0, self_1, n_0_2, n_1_3, total_1_4, t_6]
block script.Controls.count_down true10 uses [ctx_0, self_1, n_0_2, n_1_3, total_1_4, t_6]
block script.Controls.count_down halt11 uses [ctx_0] facts [isRun(ctx_0)]
block script.Controls.count_down go12 uses [ctx_0, self_1, n_0_2, r_13]
block script.Controls.count_down chk13 uses [ctx_0, self_1, n_0_2, r_13] facts [isRun(ctx_0)]
block script.Controls.grid out1 uses [ctx_0, self_1, rows_0_2, columns_0_3]
block script.Controls.grid head_2 uses [ctx_0, self_1, rows_0_2, columns_0_3]
block script.Controls.grid out3 uses [ctx_0, self_1, rows_0_2, columns_0_3, cells_1_4, r_1_5]
block script.Controls.grid false4 uses [ctx_0, self_1, rows_0_2, columns_0_3, cells_1_4, r_1_5]
block script.Controls.grid true5 uses [ctx_0, self_1, rows_0_2, columns_0_3, cells_1_4, r_1_5]
block script.Controls.grid out6 uses [ctx_0, self_1, rows_0_2, columns_0_3, cells_1_4, r_1_5]
block script.Controls.grid head_1_7 uses [ctx_0, self_1, rows_0_2, columns_0_3, cells_1_4, r_1_5]
block script.Controls.grid out8 uses [ctx_0, self_1, rows_0_2, columns_0_3, cells_1_4, r_1_5, cells_2_7, c_1_8]
block script.Controls.grid false9 uses [ctx_0, self_1, rows_0_2, columns_0_3, cells_1_4, r_1_5, cells_2_7, c_1_8]
block script.Controls.grid true10 uses [ctx_0, self_1, rows_0_2, columns_0_3, cells_1_4, r_1_5, cells_2_7, c_1_8]
block script.Controls.grid halt11 uses [ctx_0] facts [isRun(ctx_0)]
block script.Controls.grid go12 uses [ctx_0, self_1, rows_0_2, columns_0_3, r_16]
block script.Controls.grid chk13 uses [ctx_0, self_1, rows_0_2, columns_0_3, r_16] facts [isRun(ctx_0)]

script.Controls.class.attach(Ctx, script.Controls) -> () {
start0(ctx_0: Ctx, self_1: script.Controls):
    end ok()
}

script.Controls.classify(Ctx, script.Controls, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.Controls, n_0_2: int):
    t_5: bool = pure ltInt(n_0_2, 0)
    case t_5 {
        false() -> false4()
        true() -> true11()
    }
out1(r_14: int, r_15: int):
    t_16: int = pure addInt(r_15, r_14)
    case ctx_0 {
        sync(i_21) -> go13()
        run(t_22) -> chk14(t_22)
    }
next_2(n_1_3: int, kind_2_4: int):
    jump out1(n_1_3, kind_2_4)
out3():
    jump out3()
false4():
    t_6: bool = pure eqInt(n_0_2, 0)
    case t_6 {
        false() -> false6()
        true() -> true7()
    }
out5():
    jump out5()
false6():
    t_7: int = pure mulInt(n_0_2, 1)
    jump next_2(t_7, 1)
true7():
    case ctx_0 {
        sync(i_12) -> go9()
        run(t_13) -> chk10(t_13)
    }
halt8(z_8: Reason):
    end stop(z_8)
go9():
    end ok(0)
chk10(z_9: &Task):
    plan_10: Empty+Reason = load rt.task_plan(z_9)
    case plan_10 {
        Empty() -> go9()
        Full(r_11) -> halt8(r_11)
    }
true11():
    jump next_2(n_0_2, -1)
halt12(z_17: Reason):
    end stop(z_17)
go13():
    end ok(t_16)
chk14(z_18: &Task):
    plan_19: Empty+Reason = load rt.task_plan(z_18)
    case plan_19 {
        Empty() -> go13()
        Full(r_20) -> halt12(r_20)
    }
}

script.Controls.count_down(Ctx, script.Controls, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.Controls, n_0_2: int):
    jump head_2(n_0_2, 0)
out1(r_13: int):
    case ctx_0 {
        sync(i_18) -> go12()
        run(t_19) -> chk13(t_19)
    }
head_2(n_1_3: int, total_1_4: int):
    t_5: bool = pure ltInt(0, n_1_3)
    case t_5 {
        false() -> false4()
        true() -> true5()
    }
out3(r_12: int):
    jump out1(r_12)
false4():
    jump out3(total_1_4)
true5():
    t_6: int = pure modInt(n_1_3, 2)
    t_8: bool = pure eqInt(t_6, 0)
    case t_8 {
        false() -> false9()
        true() -> true10()
    }
out6(r_10: int):
    t_11: int = pure subInt(n_1_3, 1)
    jump head_2(t_11, r_10)
next_7(total_2_7: int):
    jump out6(total_2_7)
out8():
    jump out8()
false9():
    jump next_7(total_1_4)
true10():
    t_9: int = pure addInt(total_1_4, n_1_3)
    jump next_7(t_9)
halt11(z_14: Reason):
    end stop(z_14)
go12():
    end ok(r_13)
chk13(z_15: &Task):
    plan_16: Empty+Reason = load rt.task_plan(z_15)
    case plan_16 {
        Empty() -> go12()
        Full(r_17) -> halt11(r_17)
    }
}

script.Controls.grid(Ctx, script.Controls, int, int) -> (int) {
start0(ctx_0: Ctx, self_1: script.Controls, rows_0_2: int, columns_0_3: int):
    jump head_2(0, 0)
out1(r_16: int):
    case ctx_0 {
        sync(i_21) -> go12()
        run(t_22) -> chk13(t_22)
    }
head_2(cells_1_4: int, r_1_5: int):
    t_6: bool = pure ltInt(r_1_5, rows_0_2)
    case t_6 {
        false() -> false4()
        true() -> true5()
    }
out3(r_15: int):
    jump out1(r_15)
false4():
    jump out3(cells_1_4)
true5():
    jump head_1_7(cells_1_4, 0)
out6(r_13: int):
    t_14: int = pure addInt(r_1_5, 1)
    jump head_2(r_13, t_14)
head_1_7(cells_2_7: int, c_1_8: int):
    t_9: bool = pure ltInt(c_1_8, columns_0_3)
    case t_9 {
        false() -> false9()
        true() -> true10()
    }
out8(r_12: int):
    jump out6(r_12)
false9():
    jump out8(cells_2_7)
true10():
    t_10: int = pure addInt(cells_2_7, 1)
    t_11: int = pure addInt(c_1_8, 1)
    jump head_1_7(t_10, t_11)
halt11(z_17: Reason):
    end stop(z_17)
go12():
    end ok(r_16)
chk13(z_18: &Task):
    plan_19: Empty+Reason = load rt.task_plan(z_18)
    case plan_19 {
        Empty() -> go12()
        Full(r_20) -> halt11(r_20)
    }
}
