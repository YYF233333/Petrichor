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

one(ctx_0: Ctx, x_1: Unowned[Script2_0], x_2: int) -> (int) {
    return(scope s_0 {
        return(x_2)
    })
}

sum(ctx_0: Ctx, x_1: Unowned[Script2_0], x_2: int, x_3: int) -> (int) {
    return(scope s_0 {
        let (t_4) = op[addInt](x_2, x_3) @sum#func_2 in
        let (t_5) = op[addInt](t_4, 1) @sum#func_7 in
        return(t_5)
    })
}

branch(ctx_0: Ctx, x_1: Unowned[Script2_0], x_2: int, x_3: bool) -> (int) {
    return(scope s_0 {
        join {
            next_2() = return(1)
        } in
        case x_3 {
            true() -> return(x_2)
            false() -> jump next_2()
        }
    })
}

compare(ctx_0: Ctx, x_1: Unowned[Script2_0], x_2: int, x_3: int) -> (int) {
    return(scope s_0 {
        join {
            next_2() = return(x_3)
        } in
        let (t_4) = op[ltInt](x_2, x_3) @compare#func_13 in
        case t_4 {
            true() -> return(x_2)
            false() -> jump next_2()
        }
    })
}

optional(ctx_0: Ctx, x_1: Unowned[Script2_0], x_2: int?) -> (int) {
    return(scope s_0 {
        join {
            next_2(p_4: int) = return(p_4)
        } in
        case x_2 {
            None() -> return(1)
            Some(p_3) -> jump next_2(p_3)
        }
    })
}

object(ctx_0: Ctx, x_1: Unowned[Script2_0], x_2: Script1_0) -> (Script1_0) {
    return(scope s_0 {
        return(x_2)
    })
}

own(ctx_0: Ctx, x_1: Unowned[Script2_0]) -> (Script1_0) {
    return(scope s_0 {
        let (t_2) = op[load member.Script2_2](x_1) @own#func_2 in
        return(t_2)
    })
}

ownMaybe(ctx_0: Ctx, x_1: Unowned[Script2_0]) -> (int?) {
    return(scope s_0 {
        let (t_2) = op[load member.Script2_22](x_1) @ownMaybe#func_2 in
        return(t_2)
    })
}

field(ctx_0: Ctx, x_1: Unowned[Script2_0], x_2: Script1_0) -> (int) {
    return(scope s_0 {
        let (t_3) = op[load member.Script1_1](x_2) @field#func_3 in
        return(t_3)
    })
}
