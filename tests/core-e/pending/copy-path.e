unit "library" at "0" [Answer]
type Object = class
type Task[R] = class
type Answer[A] = { ok(A), fault(Fault) }
prim indexFrom(int, int) -> int
prim Vector2i.axis(Vector2i, int) -> int pre inRange(#1, 2) else IndexOutOfRange
prim Vector2i.with_axis(Vector2i, int, int) -> Vector2i pre inRange(#1, 2) else IndexOutOfRange
storage array.at[Vector2i](Array[Vector2i], int): Vector2i shared pre inRange(#1, @array.size[Vector2i](#0)) else IndexOutOfRange write pre @array.writable[Vector2i](#0) else ReadOnly
storage array.size[Vector2i](Array[Vector2i]): int ro shared
storage array.writable[Vector2i](Array[Vector2i]): bool ro shared
storage rt.task_plan(Task): Reason ro shared
request rt.fail.IndexOutOfRange(Site) fails IndexOutOfRange { failed(Fault) fault }
request rt.fail.ReadOnly(Site) fails ReadOnly { failed(Fault) fault }
request value.drop[Array[Vector2i]](Array[Vector2i]) take [0] yields releases { done() }
request task.release(Task) take [0] yields releases { done() }
request task.start.script.A.func.axis(Ctx) yields enters script.A.func.axis { started(Task[int]) failed(Fault) fault }
request task.wait[int](Task[int]) borrow [0] yields { waiting(Ticket[Answer[int]]) failed(Fault) fault }
contract script.A.func.axis(Ctx) -> (int) ctx run final { ok fault stop }
contract script.A.func.bump(Ctx, Array[Vector2i]) -> () ctx run final { ok fault stop }

script.A.func.axis(ctx: Ctx) -> (int) {
    0
}

script.A.func.bump(ctx: Ctx, rows: Array[Vector2i]) -> () {
    scope s_0 {
        let (t_0) = op[ask task.start.script.A.func.axis](ctx) @bump#func_11 in
        let (axis_0) = case await(op[ask task.wait[int]](t_0) @bump#func_8) @bump#func_8 {
            ok(v_0) -> v_0
            fault(f_0) -> fail @bump#func_8 (f_0)
        } in
        let (j_0) = op[indexFrom](-1, op[load array.size[Vector2i]](rows) @bump#func_4) @bump#func_4 in
        let (old_0) = op[load array.at[Vector2i]](rows, j_0) @bump#func_4 in
        seq(
            op[swapIn array.at[Vector2i]](rows, j_0, op[Vector2i.with_axis](old_0, axis_0, op[addInt](op[Vector2i.axis](old_0, axis_0) @bump#func_7, 3) @bump#func_1) @bump#func_1) @bump#func_1,
            values()
        )
    }
}
