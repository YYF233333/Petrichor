type Object = class
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request func.new.script.A.mix() enters script.A.mix { made(func(int, int =, ...int) -> int) }
request func.new.script.A.bound_0(func(int, int =, ...int) -> int, int) take [0] enters script.A.bound_0 { made(func(int) -> int) }
request value.drop[func(int) -> int](func(int) -> int) take [0] yields releases { done() }
request array.new[int](Type[int]) { done(Array[int]) }
request value.drop[Array[int]](Array[int]) take [0] yields releases { done() }
request value.drop[{ A1(int), A2(int, int, Array[int]) }]({ A1(int), A2(int, int, Array[int]) }) take [0] yields releases { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.A.mix(Ctx, { A1(int), A2(int, int, Array[int]) }) -> (int) delta 1 { ok fault stop }
contract script.A.bound_0(Ctx, &func(int, int =, ...int) -> int, int, int) -> (int) delta 0 { ok fault stop }
contract script.A.demo(Ctx) -> (int) delta 1 { ok fault stop }

script.A.mix(ctx: Ctx, args: { A1(int), A2(int, int, Array[int]) }) -> (int) {
    join {
        body(a_0: int, b_0: int, more_0: Array[int]) = return(scope s_0 {
            op[subInt](a_0, b_0) @L2_11_16
        })
    } in
    case args {
        A1(a_1) -> jump body(a_1, 1, op[ask array.new[int]](op[type int]() @ℓ) @ℓ)
        A2(a_2, b_2, more_2) -> jump body(a_2, b_2, more_2)
    }
}

script.A.bound_0(ctx: Ctx, f: &func(int, int =, ...int) -> int, b1: int, a1: int) -> (int) {
    op[value](ctx, f, op[make { A1(int), A2(int, int, Array[int]) } A2](a1, b1, op[ask array.new[int]](op[type int]() @ℓ) @ℓ) @ℓ) @ℓ
}

script.A.demo(ctx: Ctx) -> (int) {
    let (g_0) = scope s_0 {
        op[ask func.new.script.A.bound_0](op[ask func.new.script.A.mix]() @L4_13_16, 4) @L4_13_24
    } in
    return(scope s_1 {
        op[value](ctx, g_0, 10) @L5_11_21
    })
}
