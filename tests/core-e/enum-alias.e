type Task[R] = class
type script.A.Dir = enum { NONE = 0, UP = 1, NORTH = 1, DOWN = 2 }
prim enum.int[script.A.Dir](script.A.Dir) -> int
request enum.of[script.A.Dir](int) { done(script.A.Dir) failed(Fault) fault }
contract script.A.func.next(Ctx, script.A.Dir) -> (script.A.Dir) delta 1 { ok fault stop }
contract script.A.func.same(Ctx, int) -> (bool) delta 1 { ok fault stop }

script.A.func.next(ctx: Ctx, d: script.A.Dir) -> (script.A.Dir) {
    case d {
        NONE() -> return(op[make script.A.Dir UP]() @next#func_14)
        UP() -> return(op[make script.A.Dir DOWN]() @next#func_25)
        DOWN() -> return(op[make script.A.Dir NONE]() @next#func_36)
    }
}

script.A.func.same(ctx: Ctx, n: int) -> (bool) {
    return(scope s_0 {
        op[eqInt](op[enum.int[script.A.Dir]](op[ask enum.of[script.A.Dir]](n) @same#func_5) @same#func_2_0, op[enum.int[script.A.Dir]](op[make script.A.Dir UP]() @same#func_9) @same#func_2_0) @same#func_2_0
    })
}
