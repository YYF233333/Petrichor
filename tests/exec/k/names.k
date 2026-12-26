type Task[R] = class
type Object = class
type RefCounted = class extends Object
type script.计数 = class extends RefCounted bound
storage member.script.计数.数量(script.计数): int shared pre @rt.binding_live.script.计数(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.计数(script.计数): bool ro shared empty BindingTerminated
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.计数.var.数量(Ctx, Unowned[script.计数]) -> (int) delta 1 { ok fault stop }
contract script.计数.class.attach(Ctx, Unowned[script.计数]) -> () ctx sync final { ok fault }
contract script.计数.加(Ctx, Unowned[script.计数], int) -> (int) delta 1 { ok fault stop }
contract script.计数.extends.加(Ctx, Unowned[script.计数], int) -> (int) ctx sync final { ok fault }
block script.计数.class.attach ok1 uses [上下文_0, 自身_1]
block script.计数.class.attach bad2 uses [上下文_0, 自身_1, z_3]
block script.计数.class.attach ok4 uses [上下文_0, 自身_1, z_3] facts [@rt.binding_live.script.计数(自身_1)]
block script.计数.class.attach bad6 uses [上下文_0, 自身_1]
block script.计数.class.attach ok8 uses [上下文_0, 自身_1] facts [depthOk(@rt.depth())]
block script.计数.加 got1 uses [上下文_0, 自身_1, 增量_2]
block script.计数.加 got2 uses [上下文_0, 自身_1, 增量_2, z_4]
block script.计数.加 bad3 uses [上下文_0, 自身_1, 增量_2, z_4]
block script.计数.加 bad5 uses [上下文_0, 自身_1, 增量_2, z_4]
block script.计数.加 ok7 uses [上下文_0, 自身_1, 增量_2, z_4] facts [@rt.binding_live.script.计数(自身_1)]
block script.计数.加 bad8 uses [上下文_0, 自身_1, 增量_2, z_4, t_5]
block script.计数.加 ok10 uses [上下文_0, 自身_1, 增量_2, z_4, t_5] facts [@rt.binding_live.script.计数(自身_1)]
block script.计数.加 bad11 uses [上下文_0, 自身_1, 增量_2]
block script.计数.加 bad13 uses [上下文_0, 自身_1, 增量_2]
block script.计数.加 ok15 uses [上下文_0, 自身_1, 增量_2] facts [@rt.binding_live.script.计数(自身_1)]
block script.计数.extends.加 ok1 uses [上下文_0, 自身_1, 增量_2]
block script.计数.extends.加 bad3 uses [上下文_0, 自身_1, 增量_2]
block script.计数.extends.加 ok5 uses [上下文_0, 自身_1, 增量_2] facts [depthOk(@rt.depth())]

script.计数.var.数量(Ctx, Unowned[script.计数]) -> (int) {
start0(上下文_0: Ctx, 自身_1: Unowned[script.计数]):
    end ok(7)
}

script.计数.class.attach(Ctx, Unowned[script.计数]) -> () {
start0(上下文_0: Ctx, 自身_1: Unowned[script.计数]):
    ok_12: bool = check depthOk(@rt.depth())
    case ok_12 {
        false() -> bad6()
        true() -> ok8()
    }
ok1(z_3: int):
    ok_7: bool = check @rt.binding_live.script.计数(自身_1)
    case ok_7 {
        false() -> bad2()
        true() -> ok4()
    }
bad2():
    ask rt.fail.BindingTerminated(class#decl_2) @class#decl_2 {
        failed(y_5) -> failed3(y_5)
    }
failed3(z_6: Fault):
    end fault(z_6)
ok4():
    old_4: Empty+int = swap member.script.计数.数量(自身_1, Full(z_3))
    end ok()
fault5(z_9: Fault):
    end fault(z_9)
bad6():
    ask rt.fail.CallDepth(class#decl_1) @class#decl_1 {
        failed(y_10) -> failed7(y_10)
    }
failed7(z_11: Fault):
    end fault(z_11)
ok8():
    call script.计数.var.数量(上下文_0, 自身_1) @class#decl_1 {
        ok(y_2) -> ok1(y_2)
        fault(y_8) -> fault5(y_8)
    }
}

script.计数.加(Ctx, Unowned[script.计数], int) -> (int) {
start0(上下文_0: Ctx, 自身_1: Unowned[script.计数], 增量_2: int):
    ok_23: bool = check @rt.binding_live.script.计数(自身_1)
    case ok_23 {
        false() -> bad13()
        true() -> ok15()
    }
got1(z_4: int):
    t_5: int = pure addInt(z_4, 增量_2)
    ok_17: bool = check @rt.binding_live.script.计数(自身_1)
    case ok_17 {
        false() -> bad8()
        true() -> ok10()
    }
got2(z_8: int):
    end ok(z_8)
bad3():
    ask rt.fail.SlotEmpty(加#func_3) @加#func_3 {
        failed(y_9) -> failed4(y_9)
    }
failed4(z_10: Fault):
    end fault(z_10)
bad5():
    ask rt.fail.BindingTerminated(加#func_3) @加#func_3 {
        failed(y_12) -> failed6(y_12)
    }
failed6(z_13: Fault):
    end fault(z_13)
ok7():
    t_7: Empty+int = load member.script.计数.数量(自身_1)
    case t_7 {
        Empty() -> bad3()
        Full(o_11) -> got2(o_11)
    }
bad8():
    ask rt.fail.BindingTerminated(加#func_2) @加#func_2 {
        failed(y_15) -> failed9(y_15)
    }
failed9(z_16: Fault):
    end fault(z_16)
ok10():
    old_6: Empty+int = swap member.script.计数.数量(自身_1, Full(t_5))
    ok_14: bool = check @rt.binding_live.script.计数(自身_1)
    case ok_14 {
        false() -> bad5()
        true() -> ok7()
    }
bad11():
    ask rt.fail.SlotEmpty(加#func_1) @加#func_1 {
        failed(y_18) -> failed12(y_18)
    }
failed12(z_19: Fault):
    end fault(z_19)
bad13():
    ask rt.fail.BindingTerminated(加#func_1) @加#func_1 {
        failed(y_21) -> failed14(y_21)
    }
failed14(z_22: Fault):
    end fault(z_22)
ok15():
    t_3: Empty+int = load member.script.计数.数量(自身_1)
    case t_3 {
        Empty() -> bad11()
        Full(o_20) -> got1(o_20)
    }
}

script.计数.extends.加(Ctx, Unowned[script.计数], int) -> (int) {
start0(上下文_0: Ctx, 自身_1: Unowned[script.计数], 增量_2: int):
    ok_9: bool = check depthOk(@rt.depth())
    case ok_9 {
        false() -> bad3()
        true() -> ok5()
    }
ok1(z_4: int):
    end ok(z_4)
fault2(z_6: Fault):
    end fault(z_6)
bad3():
    ask rt.fail.CallDepth(加#func_1) @加#func_1 {
        failed(y_7) -> failed4(y_7)
    }
failed4(z_8: Fault):
    end fault(z_8)
ok5():
    call script.计数.加(上下文_0, 自身_1, 增量_2) @加#func_1 {
        ok(y_3) -> ok1(y_3)
        fault(y_5) -> fault2(y_5)
    }
}
