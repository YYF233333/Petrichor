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
contract script.Members.class.attach(Ctx, script.Members) -> () ctx sync final { ok fault }
contract script.Members.hit(Ctx, script.Members, int) -> (bool) delta 1 { ok fault stop }
contract script.Members.pass_on(Ctx, script.Members, int) -> (bool) delta 1 { ok fault stop }
block script.Members.var.hits halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Members.var.hits go2 uses [ctx_0, self_1]
block script.Members.var.hits chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Members.var.alive halt1 uses [ctx_0] facts [isRun(ctx_0)]
block script.Members.var.alive go2 uses [ctx_0, self_1]
block script.Members.var.alive chk3 uses [ctx_0, self_1] facts [isRun(ctx_0)]
block script.Members.class.attach ok1 uses [ctx_0, self_1]
block script.Members.class.attach ok2 uses [ctx_0, self_1]
block script.Members.class.attach bad3 uses [ctx_0, self_1]
block script.Members.class.attach ok5 uses [ctx_0, self_1] facts [@rt.binding_live.script.Members(self_1)]
block script.Members.class.attach bad6 uses [ctx_0, self_1, z_6]
block script.Members.class.attach ok8 uses [ctx_0, self_1, z_6] facts [@rt.binding_live.script.Members(self_1)]
block script.Members.class.attach bad10 uses [ctx_0, self_1]
block script.Members.class.attach ok12 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Members.class.attach bad13 uses [ctx_0, self_1, z_3]
block script.Members.class.attach ok15 uses [ctx_0, self_1, z_3] facts [@rt.binding_live.script.Members(self_1)]
block script.Members.class.attach bad17 uses [ctx_0, self_1]
block script.Members.class.attach ok19 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Members.hit got1 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit got2 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit out3 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit next_4 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit got6 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit false7 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit true8 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit bad9 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit ok11 uses [ctx_0, self_1, damage_0_2] facts [@rt.binding_live.script.Members(self_1)]
block script.Members.hit bad12 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit bad14 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit ok16 uses [ctx_0, self_1, damage_0_2] facts [@rt.binding_live.script.Members(self_1)]
block script.Members.hit got17 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit halt18 uses [ctx_0] facts [isRun(ctx_0)]
block script.Members.hit go19 uses [ctx_0, self_1, damage_0_2, z_25]
block script.Members.hit chk20 uses [ctx_0, self_1, damage_0_2, z_25] facts [isRun(ctx_0)]
block script.Members.hit bad21 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit bad23 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit ok25 uses [ctx_0, self_1, damage_0_2] facts [@rt.binding_live.script.Members(self_1)]
block script.Members.hit bad26 uses [ctx_0, self_1, damage_0_2, t_9]
block script.Members.hit ok28 uses [ctx_0, self_1, damage_0_2, t_9] facts [@rt.binding_live.script.Members(self_1)]
block script.Members.hit bad29 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit bad31 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit ok33 uses [ctx_0, self_1, damage_0_2] facts [@rt.binding_live.script.Members(self_1)]
block script.Members.hit bad34 uses [ctx_0, self_1, damage_0_2, t_5]
block script.Members.hit ok36 uses [ctx_0, self_1, damage_0_2, t_5] facts [@rt.binding_live.script.Members(self_1)]
block script.Members.hit bad37 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit bad39 uses [ctx_0, self_1, damage_0_2]
block script.Members.hit ok41 uses [ctx_0, self_1, damage_0_2] facts [@rt.binding_live.script.Members(self_1)]
block script.Members.pass_on got1 uses [ctx_0, self_1, damage_0_2]
block script.Members.pass_on out2 uses [ctx_0, self_1, damage_0_2, z_4, t_5]
block script.Members.pass_on got3 uses [ctx_0, self_1, damage_0_2, z_4, t_5]
block script.Members.pass_on false4 uses [ctx_0, self_1, damage_0_2, z_4, t_5]
block script.Members.pass_on true6 uses [ctx_0, self_1, damage_0_2, z_4, t_5]
block script.Members.pass_on ok7 uses [ctx_0, self_1, damage_0_2, z_4, t_5]
block script.Members.pass_on halt8 uses [ctx_0] facts [isRun(ctx_0)]
block script.Members.pass_on go9 uses [ctx_0, self_1, damage_0_2, z_4, t_5, z_11]
block script.Members.pass_on chk10 uses [ctx_0, self_1, damage_0_2, z_4, t_5, z_11] facts [isRun(ctx_0)]
block script.Members.pass_on stop12 uses [ctx_0] facts [isRun(ctx_0)]
block script.Members.pass_on bad13 uses [ctx_0, self_1, damage_0_2, z_4, t_5]
block script.Members.pass_on ok15 uses [ctx_0, self_1, damage_0_2, z_4, t_5] facts [depthOk(@rt.depth())]
block script.Members.pass_on bad16 uses [ctx_0, self_1, damage_0_2, z_4, t_5]
block script.Members.pass_on halt18 uses [ctx_0] facts [isRun(ctx_0)]
block script.Members.pass_on go19 uses [ctx_0, self_1, damage_0_2, z_4, t_5, r_28]
block script.Members.pass_on chk20 uses [ctx_0, self_1, damage_0_2, z_4, t_5, r_28] facts [isRun(ctx_0)]
block script.Members.pass_on bad21 uses [ctx_0, self_1, damage_0_2]
block script.Members.pass_on bad23 uses [ctx_0, self_1, damage_0_2]
block script.Members.pass_on ok25 uses [ctx_0, self_1, damage_0_2] facts [@rt.binding_live.script.Members(self_1)]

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

script.Members.class.attach(Ctx, script.Members) -> () {
start0(ctx_0: Ctx, self_1: script.Members):
    ok_27: bool = check depthOk(@rt.depth())
    case ok_27 {
        false() -> bad17()
        true() -> ok19()
    }
ok1(z_3: int):
    ok_22: bool = check @rt.binding_live.script.Members(self_1)
    case ok_22 {
        false() -> bad13()
        true() -> ok15()
    }
ok2(z_6: bool):
    ok_14: bool = check @rt.binding_live.script.Members(self_1)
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
    ask rt.fail.BindingTerminated(alive#init_0) @alive#init_0 {
        failed(y_12) -> failed7(y_12)
    }
failed7(z_13: Fault):
    end fault(z_13)
ok8():
    old_7: Empty+bool = swap member.script.Members.alive(self_1, Full(z_6))
    ok_11: bool = check @rt.binding_live.script.Members(self_1)
    case ok_11 {
        false() -> bad3()
        true() -> ok5()
    }
fault9(z_16: Fault):
    end fault(z_16)
bad10():
    ask rt.fail.CallDepth(alive#init_0) @alive#init_0 {
        failed(y_17) -> failed11(y_17)
    }
failed11(z_18: Fault):
    end fault(z_18)
ok12():
    call script.Members.var.alive(ctx_0, self_1) @alive#init_0 {
        ok(y_5) -> ok2(y_5)
        fault(y_15) -> fault9(y_15)
    }
bad13():
    ask rt.fail.BindingTerminated(hits#init_0) @hits#init_0 {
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
    ask rt.fail.CallDepth(hits#init_0) @hits#init_0 {
        failed(y_25) -> failed18(y_25)
    }
failed18(z_26: Fault):
    end fault(z_26)
ok19():
    call script.Members.var.hits(ctx_0, self_1) @hits#init_0 {
        ok(y_2) -> ok1(y_2)
        fault(y_23) -> fault16(y_23)
    }
}

script.Members.hit(Ctx, script.Members, int) -> (bool) {
start0(ctx_0: Ctx, self_1: script.Members, damage_0_2: int):
    ok_55: bool = check @rt.binding_live.script.Members(self_1)
    case ok_55 {
        false() -> bad39()
        true() -> ok41()
    }
got1(z_4: int):
    t_5: int = pure addInt(z_4, 1)
    ok_49: bool = check @rt.binding_live.script.Members(self_1)
    case ok_49 {
        false() -> bad34()
        true() -> ok36()
    }
got2(z_8: int):
    t_9: int = pure subInt(z_8, damage_0_2)
    ok_40: bool = check @rt.binding_live.script.Members(self_1)
    case ok_40 {
        false() -> bad26()
        true() -> ok28()
    }
out3():
    ok_37: bool = check @rt.binding_live.script.Members(self_1)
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
    ok_17: bool = check @rt.binding_live.script.Members(self_1)
    case ok_17 {
        false() -> bad9()
        true() -> ok11()
    }
bad9():
    ask rt.fail.BindingTerminated(hit#func_19) @hit#func_19 {
        failed(y_15) -> failed10(y_15)
    }
failed10(z_16: Fault):
    end fault(z_16)
ok11():
    old_14: Empty+bool = swap member.script.Members.alive(self_1, Full(false))
    jump next_4()
bad12():
    ask rt.fail.SlotEmpty(hit#func_16) @hit#func_16 {
        failed(y_18) -> failed13(y_18)
    }
failed13(z_19: Fault):
    end fault(z_19)
bad14():
    ask rt.fail.BindingTerminated(hit#func_16) @hit#func_16 {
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
    ask rt.fail.SlotEmpty(hit#func_23) @hit#func_23 {
        failed(y_32) -> failed22(y_32)
    }
failed22(z_33: Fault):
    end fault(z_33)
bad23():
    ask rt.fail.BindingTerminated(hit#func_23) @hit#func_23 {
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
    ask rt.fail.BindingTerminated(hit#func_4) @hit#func_4 {
        failed(y_38) -> failed27(y_38)
    }
failed27(z_39: Fault):
    end fault(z_39)
ok28():
    old_10: Empty+int = swap member.script.Members.limit(self_1, Full(t_9))
    ok_23: bool = check @rt.binding_live.script.Members(self_1)
    case ok_23 {
        false() -> bad14()
        true() -> ok16()
    }
bad29():
    ask rt.fail.SlotEmpty(hit#func_11) @hit#func_11 {
        failed(y_41) -> failed30(y_41)
    }
failed30(z_42: Fault):
    end fault(z_42)
bad31():
    ask rt.fail.BindingTerminated(hit#func_11) @hit#func_11 {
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
    ask rt.fail.BindingTerminated(hit#func_1) @hit#func_1 {
        failed(y_47) -> failed35(y_47)
    }
failed35(z_48: Fault):
    end fault(z_48)
ok36():
    old_6: Empty+int = swap member.script.Members.hits(self_1, Full(t_5))
    ok_46: bool = check @rt.binding_live.script.Members(self_1)
    case ok_46 {
        false() -> bad31()
        true() -> ok33()
    }
bad37():
    ask rt.fail.SlotEmpty(hit#func_2) @hit#func_2 {
        failed(y_50) -> failed38(y_50)
    }
failed38(z_51: Fault):
    end fault(z_51)
bad39():
    ask rt.fail.BindingTerminated(hit#func_2) @hit#func_2 {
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
    ok_40: bool = check @rt.binding_live.script.Members(self_1)
    case ok_40 {
        false() -> bad23()
        true() -> ok25()
    }
got1(z_4: script.Members):
    t_5: int = pure addInt(damage_0_2, 1)
    t_6: Empty+bool = load rt.binding_live.script.Members(z_4)
    case t_6 {
        Empty() -> bad16()
        Full(o_27) -> got3(o_27)
    }
out2(r_28: bool):
    case ctx_0 {
        sync(i_33) -> go19()
        run(t_34) -> chk20(t_34)
    }
got3(z_7: bool):
    case z_7 {
        false() -> false4()
        true() -> true6()
    }
false4():
    ask rt.fail.BindingTerminated(pass_on#func_5) @pass_on#func_5 {
        failed(y_8) -> failed5(y_8)
    }
failed5(z_9: Fault):
    end fault(z_9)
true6():
    ok_24: bool = check depthOk(@rt.depth())
    case ok_24 {
        false() -> bad13()
        true() -> ok15()
    }
ok7(z_11: bool):
    case ctx_0 {
        sync(i_16) -> go9()
        run(t_17) -> chk10(t_17)
    }
halt8(z_12: Reason):
    end stop(z_12)
go9():
    jump out2(z_11)
chk10(z_13: &Task):
    plan_14: Empty+Reason = load rt.task_plan(z_13)
    case plan_14 {
        Empty() -> go9()
        Full(r_15) -> halt8(r_15)
    }
fault11(z_19: Fault):
    end fault(z_19)
stop12(z_21: Reason):
    end stop(z_21)
bad13():
    ask rt.fail.CallDepth(pass_on#func_5) @pass_on#func_5 {
        failed(y_22) -> failed14(y_22)
    }
failed14(z_23: Fault):
    end fault(z_23)
ok15():
    call script.Members.hit(ctx_0, z_4, t_5) @pass_on#func_5 {
        ok(y_10) -> ok7(y_10)
        fault(y_18) -> fault11(y_18)
        stop(y_20) -> stop12(y_20)
    }
bad16():
    ask rt.fail.BindingTerminated(pass_on#func_5) @pass_on#func_5 {
        failed(y_25) -> failed17(y_25)
    }
failed17(z_26: Fault):
    end fault(z_26)
halt18(z_29: Reason):
    end stop(z_29)
go19():
    end ok(r_28)
chk20(z_30: &Task):
    plan_31: Empty+Reason = load rt.task_plan(z_30)
    case plan_31 {
        Empty() -> go19()
        Full(r_32) -> halt18(r_32)
    }
bad21():
    ask rt.fail.SlotEmpty(pass_on#func_3) @pass_on#func_3 {
        failed(y_35) -> failed22(y_35)
    }
failed22(z_36: Fault):
    end fault(z_36)
bad23():
    ask rt.fail.BindingTerminated(pass_on#func_3) @pass_on#func_3 {
        failed(y_38) -> failed24(y_38)
    }
failed24(z_39: Fault):
    end fault(z_39)
ok25():
    t_3: Empty+script.Members = load member.script.Members.peer(self_1)
    case t_3 {
        Empty() -> bad21()
        Full(o_37) -> got1(o_37)
    }
}
