type Task[R] = class
type script.A.Side = enum { LEFT = 0, RIGHT = 5 }
prim enum.int[script.A.Side](script.A.Side) -> int
request enum.of[script.A.Side](int) { done(script.A.Side) failed(Fault) fault }
contract script.A.func.flip(Ctx, script.A.Side) -> (script.A.Side) delta 1 { ok fault stop }
contract script.A.func.code(Ctx, int) -> (int) delta 1 { ok fault stop }

script.A.func.flip(ctx: Ctx, s: script.A.Side) -> (script.A.Side) {
    case s {
        LEFT() -> return(op[make script.A.Side RIGHT]() @flip#func_14)
        RIGHT() -> return(op[make script.A.Side LEFT]() @flip#func_25)
    }
}

script.A.func.code(ctx: Ctx, n: int) -> (int) {
    let (s_0) = scope s_0 {
        op[ask enum.of[script.A.Side]](n) @code#func_4
    } in
    return(scope s_1 {
        op[addInt](op[enum.int[script.A.Side]](s_0) @code#func_8, 1) @code#func_7_0
    })
}
