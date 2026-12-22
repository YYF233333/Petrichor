type script.A.Side = enum { LEFT = 0, RIGHT = 5 }
prim enum.int[script.A.Side](script.A.Side) -> int
request enum.of[script.A.Side](int) { done(script.A.Side) failed(Fault) fault }
contract script.A.flip(Ctx, script.A.Side) -> (script.A.Side) delta 1 { ok fault stop }
contract script.A.code(Ctx, int) -> (int) delta 1 { ok fault stop }

script.A.flip(ctx: Ctx, s: script.A.Side) -> (script.A.Side) {
    case s {
        LEFT() -> return(op[make script.A.Side RIGHT]() @L4_20_30)
        RIGHT() -> return(op[make script.A.Side LEFT]() @L5_21_30)
    }
}

script.A.code(ctx: Ctx, n: int) -> (int) {
    let (s_0) = scope s_0 {
        op[ask enum.of[script.A.Side]](n) @L7_10_17
    } in
    return(scope s_1 {
        op[addInt](op[enum.int[script.A.Side]](s_0) @L8_8_9, 1) @L8_8_13
    })
}
