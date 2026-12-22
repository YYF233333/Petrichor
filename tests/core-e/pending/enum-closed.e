type script.Side = enum { LEFT = 0, RIGHT = 5 }
prim enum.int[script.Side](script.Side) -> int
request enum.of[script.Side](int) { done(script.Side) failed(Fault) fault }
contract script.A.flip(Ctx, script.Side) -> (script.Side) delta 1 { ok fault stop }
contract script.A.code(Ctx, int) -> (int) delta 1 { ok fault stop }

script.A.flip(ctx: Ctx, s: script.Side) -> (script.Side) {
    case s {
        LEFT() -> return(op[make script.Side RIGHT]() @L4_26_36)
        RIGHT() -> return(op[make script.Side LEFT]() @L5_27_36)
    }
}

script.A.code(ctx: Ctx, n: int) -> (int) {
    let (s_0) = scope s_0 {
        op[ask enum.of[script.Side]](n) @L7_13_20
    } in
    return(scope s_1 {
        op[addInt](op[enum.int[script.Side]](s_0) @L8_11_12, 1) @L8_11_16
    })
}
