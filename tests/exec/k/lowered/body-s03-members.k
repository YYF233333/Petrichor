type Object = class
type Node = class extends Object
type script.Members = class extends Node
type Task[R] = class
storage member.script.Members.alive(script.Members): bool shared pre @rt.binding_live(#0) else BindingTerminated empty SlotEmpty
storage member.script.Members.hits(script.Members): int shared pre @rt.binding_live(#0) else BindingTerminated empty SlotEmpty
storage member.script.Members.limit(script.Members): int shared pre @rt.binding_live(#0) else BindingTerminated empty SlotEmpty
storage member.script.Members.peer(script.Members): script.Members shared pre @rt.binding_live(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live(Object): bool ro shared empty BindingTerminated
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
block script.Members.var.hits halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Members.var.hits go2 uses [ctx_0, self_1]
block script.Members.var.hits chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Members.var.alive halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Members.var.alive go2 uses [ctx_0, self_1]
block script.Members.var.alive chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Members.class.new ok1 uses [ctx_0, self_1]
block script.Members.class.new ok2 uses [ctx_0, self_1]
block script.Members.class.new bad3 uses [ctx_0, self_1]
block script.Members.class.new ok5 uses [ctx_0, self_1] facts [@rt.binding_live(self_1)]
block script.Members.class.new bad6 uses [ctx_0, self_1, z_6]
block script.Members.class.new ok8 uses [ctx_0, self_1, z_6] facts [@rt.binding_live(self_1)]
block script.Members.class.new bad10 uses [ctx_0, self_1]
block script.Members.class.new ok12 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Members.class.new bad13 uses [ctx_0, self_1, z_3]
block script.Members.class.new ok15 uses [ctx_0, self_1, z_3] facts [@rt.binding_live(self_1)]
block script.Members.class.new bad17 uses [ctx_0, self_1]
block script.Members.class.new ok19 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Members.hit got1 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit got2 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit out3 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit next_4 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit got6 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit false7 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit true8 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit bad9 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit ok11 uses [ctx_0, self_1, damage_0_2] facts [@rt.binding_live(self_1)]
block script.Members.hit bad12 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit bad14 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit ok16 uses [ctx_0, self_1, damage_0_2] facts [@rt.binding_live(self_1)]
block script.Members.hit got17 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit halt18 uses [ctx_0] facts [isRun(ctx_0)]
block script.Members.hit go19 uses [ctx_0, self_1, damage_0_2, z_25]
block script.Members.hit chk20 uses [ctx_0, self_1, damage_0_2, z_25] facts [isRun(ctx_0)]
block script.Members.hit bad21 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit bad23 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit ok25 uses [ctx_0, self_1, damage_0_2] facts [@rt.binding_live(self_1)]
block script.Members.hit bad26 uses [ctx_0, self_1, damage_0_2, t_9]
block script.Members.hit ok28 uses [ctx_0, self_1, damage_0_2, t_9] facts [@rt.binding_live(self_1)]
block script.Members.hit bad29 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit bad31 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit ok33 uses [ctx_0, self_1, damage_0_2] facts [@rt.binding_live(self_1)]
block script.Members.hit bad34 uses [ctx_0, self_1, damage_0_2, t_5]
block script.Members.hit ok36 uses [ctx_0, self_1, damage_0_2, t_5] facts [@rt.binding_live(self_1)]
block script.Members.hit bad37 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit bad39 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit ok41 uses [ctx_0, self_1, damage_0_2] facts [@rt.binding_live(self_1)]
block script.Members.pass_on got1 uses [ctx_0, self_1, damage_0_2]
block script.Members.pass_on out2 uses [ctx_0, self_1, damage_0_2, z_4, t_5]
block script.Members.pass_on got3 uses [ctx_0, self_1, damage_0_2, z_4, t_5, t_6]
block script.Members.pass_on false4 uses [ctx_0, self_1, damage_0_2, z_4, t_5]
block script.Members.pass_on true6 uses [ctx_0, self_1, damage_0_2, z_4, t_5]
block script.Members.pass_on ok7 uses [ctx_0, self_1, damage_0_2, z_4, t_5]
block script.Members.pass_on halt8 uses [ctx_0] facts [isRun(ctx_0)]
block script.Members.pass_on go9 uses [ctx_0, self_1, damage_0_2, z_4, t_5, z_12]
block script.Members.pass_on chk10 uses [ctx_0, self_1, damage_0_2, z_4, t_5, z_12] facts [isRun(ctx_0)]
block script.Members.pass_on stop12 uses [ctx_0] facts [isRun(ctx_0)]
block script.Members.pass_on bad13 uses [ctx_0, self_1, damage_0_2, z_4, t_5]
block script.Members.pass_on ok15 uses [ctx_0, self_1, damage_0_2, z_4, t_5] facts [depthOk(@rt.depth())]
block script.Members.pass_on bad16 uses [ctx_0, self_1, damage_0_2, z_4, t_5, t_6]
block script.Members.pass_on halt18 uses [ctx_0] facts [isRun(ctx_0)]
block script.Members.pass_on go19 uses [ctx_0, self_1, damage_0_2, z_4, t_5, r_29]
block script.Members.pass_on chk20 uses [ctx_0, self_1, damage_0_2, z_4, t_5, r_29] facts [isRun(ctx_0)]
block script.Members.pass_on bad21 uses [ctx_0, self_1, damage_0_2]
block script.Members.pass_on bad23 uses [ctx_0, self_1, damage_0_2]
block script.Members.pass_on ok25 uses [ctx_0, self_1, damage_0_2] facts [@rt.binding_live(self_1)]

script.Members.var.hits(Ctx, script.Members) -> (int) {
start0(ctx_0: Ctx, self_1: script.Members):
    case ctx_0 {
        sync(i_6) -> go2()
        run(t_7) -> chk3(t_7)
    }
halt1(z_2: Reason):
    end stop(z_2)
go2():
    end ok(0)
chk3(z_3: &Task):
    plan_4: Empty+Reason = load rt.task_plan(z_3)
    case plan_4 {
        Empty() -> go2()
        Full(r_5) -> halt1(r_5)
    }
}

script.Members.var.alive(Ctx, script.Members) -> (bool) {
start0(ctx_0: Ctx, self_1: script.Members):
    case ctx_0 {
        sync(i_6) -> go2()
        run(t_7) -> chk3(t_7)
    }
halt1(z_2: Reason):
    end stop(z_2)
go2():
    end ok(true)
chk3(z_3: &Task):
    plan_4: Empty+Reason = load rt.task_plan(z_3)
    case plan_4 {
        Empty() -> go2()
        Full(r_5) -> halt1(r_5)
    }
}

script.Members.class.new(Ctx, script.Members) -> () {
start0(ctx_0: Ctx, self_1: script.Members):
    ok_27: bool = check depthOk(@rt.depth())
    case ok_27 {
        false() -> bad17()
        true() -> ok19()
    }
ok1(z_3: int):
    ok_22: bool = check @rt.binding_live(self_1)
    case ok_22 {
        false() -> bad13()
        true() -> ok15()
    }
ok2(z_6: bool):
    ok_14: bool = check @rt.binding_live(self_1)
    case ok_14 {
        false() -> bad6()
        true() -> ok8()
    }
bad3():
    ask rt.fail.BindingTerminated(ℓ) @ℓ {
        failed(y_9) -> failed4(y_9)
    }
failed4(z_10: Fault):
    end fault(z_10)
ok5():
    old_8: Empty+int = swap member.script.Members.limit(self_1, Full(0))
    end ok()
bad6():
    ask rt.fail.BindingTerminated(L1_0_1) @L1_0_1 {
        failed(y_12) -> failed7(y_12)
    }
failed7(z_13: Fault):
    end fault(z_13)
ok8():
    old_7: Empty+bool = swap member.script.Members.alive(self_1, Full(z_6))
    ok_11: bool = check @rt.binding_live(self_1)
    case ok_11 {
        false() -> bad3()
        true() -> ok5()
    }
fault9(z_16: Fault):
    end fault(z_16)
bad10():
    ask rt.fail.CallDepth(L1_0_1) @L1_0_1 {
        failed(y_17) -> failed11(y_17)
    }
failed11(z_18: Fault):
    end fault(z_18)
ok12():
    call script.Members.var.alive(ctx_0, self_1) @L1_0_1 {
        ok(y_5) -> ok2(y_5)
        fault(y_15) -> fault9(y_15)
    }
bad13():
    ask rt.fail.BindingTerminated(L0_0_1) @L0_0_1 {
        failed(y_20) -> failed14(y_20)
    }
failed14(z_21: Fault):
    end fault(z_21)
ok15():
    old_4: Empty+int = swap member.script.Members.hits(self_1, Full(z_3))
    ok_19: bool = check depthOk(@rt.depth())
    case ok_19 {
        false() -> bad10()
        true() -> ok12()
    }
fault16(z_24: Fault):
    end fault(z_24)
bad17():
    ask rt.fail.CallDepth(L0_0_1) @L0_0_1 {
        failed(y_25) -> failed18(y_25)
    }
failed18(z_26: Fault):
    end fault(z_26)
ok19():
    call script.Members.var.hits(ctx_0, self_1) @L0_0_1 {
        ok(y_2) -> ok1(y_2)
        fault(y_23) -> fault16(y_23)
    }
}

script.Members.hit(Ctx, script.Members, int) -> (bool) {
start0(ctx_0: Ctx, self_1: script.Members, damage_0_2: int):
    ok_55: bool = check @rt.binding_live(self_1)
    case ok_55 {
        false() -> bad39()
        true() -> ok41()
    }
got1(z_4: int):
    t_5: int = pure addInt(z_4, 1)
    ok_49: bool = check @rt.binding_live(self_1)
    case ok_49 {
        false() -> bad34()
        true() -> ok36()
    }
got2(z_8: int):
    t_9: int = pure subInt(z_8, damage_0_2)
    ok_40: bool = check @rt.binding_live(self_1)
    case ok_40 {
        false() -> bad26()
        true() -> ok28()
    }
out3():
    ok_37: bool = check @rt.binding_live(self_1)
    case ok_37 {
        false() -> bad23()
        true() -> ok25()
    }
next_4():
    jump out3()
out5():
    jump out5()
got6(z_12: int):
    t_13: bool = pure leInt(z_12, 0)
    case t_13 {
        false() -> false7()
        true() -> true8()
    }
false7():
    jump next_4()
true8():
    ok_17: bool = check @rt.binding_live(self_1)
    case ok_17 {
        false() -> bad9()
        true() -> ok11()
    }
bad9():
    ask rt.fail.BindingTerminated(L0_23_26) @L0_23_26 {
        failed(y_15) -> failed10(y_15)
    }
failed10(z_16: Fault):
    end fault(z_16)
ok11():
    old_14: Empty+bool = swap member.script.Members.alive(self_1, Full(false))
    jump next_4()
bad12():
    ask rt.fail.SlotEmpty(L0_17_18) @L0_17_18 {
        failed(y_18) -> failed13(y_18)
    }
failed13(z_19: Fault):
    end fault(z_19)
bad14():
    ask rt.fail.BindingTerminated(L0_17_18) @L0_17_18 {
        failed(y_21) -> failed15(y_21)
    }
failed15(z_22: Fault):
    end fault(z_22)
ok16():
    t_11: Empty+int = load member.script.Members.limit(self_1)
    case t_11 {
        Empty() -> bad12()
        Full(o_20) -> got6(o_20)
    }
got17(z_25: bool):
    case ctx_0 {
        sync(i_30) -> go19()
        run(t_31) -> chk20(t_31)
    }
halt18(z_26: Reason):
    end stop(z_26)
go19():
    end ok(z_25)
chk20(z_27: &Task):
    plan_28: Empty+Reason = load rt.task_plan(z_27)
    case plan_28 {
        Empty() -> go19()
        Full(r_29) -> halt18(r_29)
    }
bad21():
    ask rt.fail.SlotEmpty(L0_29_30) @L0_29_30 {
        failed(y_32) -> failed22(y_32)
    }
failed22(z_33: Fault):
    end fault(z_33)
bad23():
    ask rt.fail.BindingTerminated(L0_29_30) @L0_29_30 {
        failed(y_35) -> failed24(y_35)
    }
failed24(z_36: Fault):
    end fault(z_36)
ok25():
    t_24: Empty+bool = load member.script.Members.alive(self_1)
    case t_24 {
        Empty() -> bad21()
        Full(o_34) -> got17(o_34)
    }
bad26():
    ask rt.fail.BindingTerminated(L0_6_15) @L0_6_15 {
        failed(y_38) -> failed27(y_38)
    }
failed27(z_39: Fault):
    end fault(z_39)
ok28():
    old_10: Empty+int = swap member.script.Members.limit(self_1, Full(t_9))
    ok_23: bool = check @rt.binding_live(self_1)
    case ok_23 {
        false() -> bad14()
        true() -> ok16()
    }
bad29():
    ask rt.fail.SlotEmpty(L0_10_13) @L0_10_13 {
        failed(y_41) -> failed30(y_41)
    }
failed30(z_42: Fault):
    end fault(z_42)
bad31():
    ask rt.fail.BindingTerminated(L0_10_13) @L0_10_13 {
        failed(y_44) -> failed32(y_44)
    }
failed32(z_45: Fault):
    end fault(z_45)
ok33():
    t_7: Empty+int = load member.script.Members.limit(self_1)
    case t_7 {
        Empty() -> bad29()
        Full(o_43) -> got2(o_43)
    }
bad34():
    ask rt.fail.BindingTerminated(L0_2_5) @L0_2_5 {
        failed(y_47) -> failed35(y_47)
    }
failed35(z_48: Fault):
    end fault(z_48)
ok36():
    old_6: Empty+int = swap member.script.Members.hits(self_1, Full(t_5))
    ok_46: bool = check @rt.binding_live(self_1)
    case ok_46 {
        false() -> bad31()
        true() -> ok33()
    }
bad37():
    ask rt.fail.SlotEmpty(L0_2_3) @L0_2_3 {
        failed(y_50) -> failed38(y_50)
    }
failed38(z_51: Fault):
    end fault(z_51)
bad39():
    ask rt.fail.BindingTerminated(L0_2_3) @L0_2_3 {
        failed(y_53) -> failed40(y_53)
    }
failed40(z_54: Fault):
    end fault(z_54)
ok41():
    t_3: Empty+int = load member.script.Members.hits(self_1)
    case t_3 {
        Empty() -> bad37()
        Full(o_52) -> got1(o_52)
    }
}

script.Members.pass_on(Ctx, script.Members, int) -> (bool) {
start0(ctx_0: Ctx, self_1: script.Members, damage_0_2: int):
    ok_41: bool = check @rt.binding_live(self_1)
    case ok_41 {
        false() -> bad23()
        true() -> ok25()
    }
got1(z_4: script.Members):
    t_5: int = pure addInt(damage_0_2, 1)
    t_6: Object = pure view(z_4)
    t_7: Empty+bool = load rt.binding_live(t_6)
    case t_7 {
        Empty() -> bad16()
        Full(o_28) -> got3(o_28)
    }
out2(r_29: bool):
    case ctx_0 {
        sync(i_34) -> go19()
        run(t_35) -> chk20(t_35)
    }
got3(z_8: bool):
    case z_8 {
        false() -> false4()
        true() -> true6()
    }
false4():
    ask rt.fail.BindingTerminated(L0_3_11) @L0_3_11 {
        failed(y_9) -> failed5(y_9)
    }
failed5(z_10: Fault):
    end fault(z_10)
true6():
    ok_25: bool = check depthOk(@rt.depth())
    case ok_25 {
        false() -> bad13()
        true() -> ok15()
    }
ok7(z_12: bool):
    case ctx_0 {
        sync(i_17) -> go9()
        run(t_18) -> chk10(t_18)
    }
halt8(z_13: Reason):
    end stop(z_13)
go9():
    jump out2(z_12)
chk10(z_14: &Task):
    plan_15: Empty+Reason = load rt.task_plan(z_14)
    case plan_15 {
        Empty() -> go9()
        Full(r_16) -> halt8(r_16)
    }
fault11(z_20: Fault):
    end fault(z_20)
stop12(z_22: Reason):
    end stop(z_22)
bad13():
    ask rt.fail.CallDepth(L0_3_11) @L0_3_11 {
        failed(y_23) -> failed14(y_23)
    }
failed14(z_24: Fault):
    end fault(z_24)
ok15():
    call script.Members.hit(ctx_0, z_4, t_5) @L0_3_11 {
        ok(y_11) -> ok7(y_11)
        fault(y_19) -> fault11(y_19)
        stop(y_21) -> stop12(y_21)
    }
bad16():
    ask rt.fail.BindingTerminated(L0_3_11) @L0_3_11 {
        failed(y_26) -> failed17(y_26)
    }
failed17(z_27: Fault):
    end fault(z_27)
halt18(z_30: Reason):
    end stop(z_30)
go19():
    end ok(r_29)
chk20(z_31: &Task):
    plan_32: Empty+Reason = load rt.task_plan(z_31)
    case plan_32 {
        Empty() -> go19()
        Full(r_33) -> halt18(r_33)
    }
bad21():
    ask rt.fail.SlotEmpty(L0_3_4) @L0_3_4 {
        failed(y_36) -> failed22(y_36)
    }
failed22(z_37: Fault):
    end fault(z_37)
bad23():
    ask rt.fail.BindingTerminated(L0_3_4) @L0_3_4 {
        failed(y_39) -> failed24(y_39)
    }
failed24(z_40: Fault):
    end fault(z_40)
ok25():
    t_3: Empty+script.Members = load member.script.Members.peer(self_1)
    case t_3 {
        Empty() -> bad21()
        Full(o_38) -> got1(o_38)
    }
}
