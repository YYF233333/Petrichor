type Task[R] = class
type Option[T] = { None(), Some(T) }
type Result[T, E] = { Ok(T), Err(E) }
type Script2_4 = (x: float, y: float)
type Enum2_7 = { Dot(), Circle(r: float) }
type Enum2_19 = { Up(), Down() }
type Object = class
type RefCounted = class extends Object
type Node = class extends Object
type Script2_0 = class extends RefCounted bound
type Script1_0 = class extends Node bound
type Script3_0 = class extends Script1_0 bound
storage alive.Script2_0(Script2_0): bool ro shared empty BindingTerminated
storage member.Script2_2(Script2_0): Script1_0 shared pre @alive.Script2_0(#0) else BindingTerminated empty SlotEmpty
storage member.Script2_22(Script2_0): int? shared pre @alive.Script2_0(#0) else BindingTerminated empty SlotEmpty
storage alive.Script1_0(Script1_0): bool ro shared empty BindingTerminated
storage member.Script1_1(Script1_0): int shared pre @alive.Script1_0(#0) else BindingTerminated empty SlotEmpty
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
contract one(Ctx, Unowned[Script2_0], int) -> (int) delta 0 { ok fault stop }
contract sum(Ctx, Unowned[Script2_0], int, int) -> (int) delta 0 { ok fault stop }
contract branch(Ctx, Unowned[Script2_0], int, bool) -> (int) delta 0 { ok fault stop }
contract compare(Ctx, Unowned[Script2_0], int, int) -> (int) delta 0 { ok fault stop }
contract optional(Ctx, Unowned[Script2_0], int?) -> (int) delta 0 { ok fault stop }
contract object(Ctx, Unowned[Script2_0], Script1_0) -> (Script1_0) delta 0 { ok fault stop }
contract own(Ctx, Unowned[Script2_0]) -> (Script1_0) delta 0 { ok fault stop }
contract ownMaybe(Ctx, Unowned[Script2_0]) -> (int?) delta 0 { ok fault stop }
contract field(Ctx, Unowned[Script2_0], Script1_0) -> (int) delta 0 { ok fault stop }
block branch next_2_2 uses [ctx_0_0, x_1_1, x_2_2, x_3_3]
block branch true4 uses [ctx_0_0, x_1_1, x_2_2, x_3_3]
block branch false5 uses [ctx_0_0, x_1_1, x_2_2, x_3_3]
block compare next_2_2 uses [ctx_0_0, x_1_1, x_2_2, x_3_3]
block compare true4 uses [ctx_0_0, x_1_1, x_2_2, x_3_3, t_4]
block compare false5 uses [ctx_0_0, x_1_1, x_2_2, x_3_3, t_4]
block optional next_2_2 uses [ctx_0_0, x_1_1, x_2_2]
block optional None4 uses [ctx_0_0, x_1_1, x_2_2]
block optional Some5 uses [ctx_0_0, x_1_1, x_2_2]
block own got1 uses [ctx_0_0, x_1_1]
block own bad2 uses [ctx_0_0, x_1_1]
block own bad4 uses [ctx_0_0, x_1_1]
block own ok6 uses [ctx_0_0, x_1_1] facts [@alive.Script2_0(x_1_1)]
block ownMaybe got1 uses [ctx_0_0, x_1_1]
block ownMaybe bad2 uses [ctx_0_0, x_1_1]
block ownMaybe bad4 uses [ctx_0_0, x_1_1]
block ownMaybe ok6 uses [ctx_0_0, x_1_1] facts [@alive.Script2_0(x_1_1)]
block field got1 uses [ctx_0_0, x_1_1, x_2_2]
block field bad2 uses [ctx_0_0, x_1_1, x_2_2]
block field bad4 uses [ctx_0_0, x_1_1, x_2_2]
block field ok6 uses [ctx_0_0, x_1_1, x_2_2] facts [@alive.Script1_0(x_2_2)]

one(Ctx, Unowned[Script2_0], int) -> (int) {
start0(ctx_0_0: Ctx, x_1_1: Unowned[Script2_0], x_2_2: int):
    end ok(x_2_2)
}

sum(Ctx, Unowned[Script2_0], int, int) -> (int) {
start0(ctx_0_0: Ctx, x_1_1: Unowned[Script2_0], x_2_2: int, x_3_3: int):
    t_4: int = pure addInt(x_2_2, x_3_3)
    t_5: int = pure addInt(t_4, 1)
    end ok(t_5)
}

branch(Ctx, Unowned[Script2_0], int, bool) -> (int) {
start0(ctx_0_0: Ctx, x_1_1: Unowned[Script2_0], x_2_2: int, x_3_3: bool):
    case x_3_3 {
        true() -> true4()
        false() -> false5()
    }
out1():
    jump out1()
next_2_2():
    end ok(1)
out3():
    jump out3()
true4():
    end ok(x_2_2)
false5():
    jump next_2_2()
}

compare(Ctx, Unowned[Script2_0], int, int) -> (int) {
start0(ctx_0_0: Ctx, x_1_1: Unowned[Script2_0], x_2_2: int, x_3_3: int):
    t_4: bool = pure ltInt(x_2_2, x_3_3)
    case t_4 {
        true() -> true4()
        false() -> false5()
    }
out1():
    jump out1()
next_2_2():
    end ok(x_3_3)
out3():
    jump out3()
true4():
    end ok(x_2_2)
false5():
    jump next_2_2()
}

optional(Ctx, Unowned[Script2_0], int?) -> (int) {
start0(ctx_0_0: Ctx, x_1_1: Unowned[Script2_0], x_2_2: int?):
    case x_2_2 {
        None() -> None4()
        Some(c_5) -> Some5(c_5)
    }
out1():
    jump out1()
next_2_2(p_4_3: int):
    end ok(p_4_3)
out3():
    jump out3()
None4():
    end ok(1)
Some5(z_4: int):
    jump next_2_2(z_4)
}

object(Ctx, Unowned[Script2_0], Script1_0) -> (Script1_0) {
start0(ctx_0_0: Ctx, x_1_1: Unowned[Script2_0], x_2_2: Script1_0):
    end ok(x_2_2)
}

own(Ctx, Unowned[Script2_0]) -> (Script1_0) {
start0(ctx_0_0: Ctx, x_1_1: Unowned[Script2_0]):
    ok_9: bool = check @alive.Script2_0(x_1_1)
    case ok_9 {
        false() -> bad4()
        true() -> ok6()
    }
got1(z_3: Script1_0):
    end ok(z_3)
bad2():
    ask rt.fail.SlotEmpty(own#func_2) @own#func_2 {
        failed(y_4) -> failed3(y_4)
    }
failed3(z_5: Fault):
    end fault(z_5)
bad4():
    ask rt.fail.BindingTerminated(own#func_2) @own#func_2 {
        failed(y_7) -> failed5(y_7)
    }
failed5(z_8: Fault):
    end fault(z_8)
ok6():
    t_2: Empty+Script1_0 = load member.Script2_2(x_1_1)
    case t_2 {
        Empty() -> bad2()
        Full(o_6) -> got1(o_6)
    }
}

ownMaybe(Ctx, Unowned[Script2_0]) -> (int?) {
start0(ctx_0_0: Ctx, x_1_1: Unowned[Script2_0]):
    ok_9: bool = check @alive.Script2_0(x_1_1)
    case ok_9 {
        false() -> bad4()
        true() -> ok6()
    }
got1(z_3: int?):
    end ok(z_3)
bad2():
    ask rt.fail.SlotEmpty(ownMaybe#func_2) @ownMaybe#func_2 {
        failed(y_4) -> failed3(y_4)
    }
failed3(z_5: Fault):
    end fault(z_5)
bad4():
    ask rt.fail.BindingTerminated(ownMaybe#func_2) @ownMaybe#func_2 {
        failed(y_7) -> failed5(y_7)
    }
failed5(z_8: Fault):
    end fault(z_8)
ok6():
    t_2: Empty+int? = load member.Script2_22(x_1_1)
    case t_2 {
        Empty() -> bad2()
        Full(o_6) -> got1(o_6)
    }
}

field(Ctx, Unowned[Script2_0], Script1_0) -> (int) {
start0(ctx_0_0: Ctx, x_1_1: Unowned[Script2_0], x_2_2: Script1_0):
    ok_10: bool = check @alive.Script1_0(x_2_2)
    case ok_10 {
        false() -> bad4()
        true() -> ok6()
    }
got1(z_4: int):
    end ok(z_4)
bad2():
    ask rt.fail.SlotEmpty(field#func_3) @field#func_3 {
        failed(y_5) -> failed3(y_5)
    }
failed3(z_6: Fault):
    end fault(z_6)
bad4():
    ask rt.fail.BindingTerminated(field#func_3) @field#func_3 {
        failed(y_8) -> failed5(y_8)
    }
failed5(z_9: Fault):
    end fault(z_9)
ok6():
    t_3: Empty+int = load member.Script1_1(x_2_2)
    case t_3 {
        Empty() -> bad2()
        Full(o_7) -> got1(o_7)
    }
}
