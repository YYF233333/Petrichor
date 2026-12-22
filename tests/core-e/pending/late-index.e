unit "library" at "0" [Answer, Result]
type Object = class
type Task[R] = class
type Result[T, E] = { Ok(T), Err(E) }
type Answer[A] = { ok(A), fault(Fault) }
prim indexFrom(int, int) -> int
prim floatOfInt(int) -> float
storage array.at[int](Array[int], int): int shared pre inRange(#1, @array.size[int](#0)) else IndexOutOfRange write pre @array.writable[int](#0) else ReadOnly
storage array.size[int](Array[int]): int ro shared
storage array.writable[int](Array[int]): bool ro shared
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
storage static.script.A.calls(): int shared empty SlotEmpty
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.IndexOutOfRange(Site) fails IndexOutOfRange { failed(Fault) fault }
request rt.fail.ReadOnly(Site) fails ReadOnly { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request value.drop[Array[int]](Array[int]) take [0] yields releases { done() }
request task.release(Task) take [0] yields releases { done() }
request task.wait[Result[int, int]](Task[Result[int, int]]) borrow [0] yields { waiting(Ticket[Answer[Result[int, int]]]) failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.A.index(Ctx) -> (int) delta 1 { ok fault stop }
contract script.A.bump(Ctx, Array[int], Task[Result[int, int]]) -> (Result[bool, float]?) ctx run final { ok fault stop }

script.A.index(ctx: Ctx) -> (int) {
    seq(
        op[swapIn static.script.A.calls](op[addInt](op[load static.script.A.calls]() @L3_4_9, 1) @L3_4_14) @L3_4_14,
        -1
    )
}

script.A.bump(ctx: Ctx, a: Array[int], t: Task[Result[int, int]]) -> (Result[bool, float]?) {
    seq(
        scope s_0 {
            let (rhs_0) = case case await(op[ask task.wait[Result[int, int]]](t) @L7_18_25) @L7_18_25 {
                ok(r_0) -> r_0
                fault(f_0) -> fail @L7_18_25 (f_0)
            } {
                Ok(v_0) -> v_0
                Err(u_0) -> return(op[make Result[bool, float]? Some](op[make Result[bool, float] Err](op[floatOfInt](u_0) @L7_17_27) @L7_17_27) @L7_17_27)
            } in
            let (i_0) = op[indexFrom](op[direct script.A.index](ctx) @L7_6_11, op[load array.size[int]](a) @L7_4_14) @L7_4_14 in
            op[swapIn array.at[int]](a, i_0, op[addInt](op[load array.at[int]](a, i_0) @L7_4_14, rhs_0) @L7_4_27) @L7_4_27
        },
        return(op[make Result[bool, float]? Some](op[make Result[bool, float] Ok](true) @L8_11_19) @L8_11_19)
    )
}
