type Object = class
storage array.size[int](Array[int]): int ro shared
storage array.writable[int](Array[int]): bool ro shared
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.ReadOnly(Site) fails ReadOnly { failed(Fault) fault }
request array.new[int](Type[int]) { done(Array[int]) }
request array.push[int](Array[int], int) borrow [0] pre @array.writable[int](#0) else ReadOnly { done() }
request value.drop[Array[int]](Array[int]) take [0] yields releases { done() }
request value.drop[{ A1(int), A2(int, int, Array[int]) }]({ A1(int), A2(int, int, Array[int]) }) take [0] yields releases { done() }
request func.new.script.A.sum() enters script.A.sum { made(func(int, int =, ...int) -> int) }
request value.copy[func(int) -> int](func(int) -> int) borrow [0] { done(func(int) -> int) }
request value.copy[func(int, int, int) -> int](func(int, int, int) -> int) borrow [0] { done(func(int, int, int) -> int) }
request value.drop[func(int, int =, ...int) -> int](func(int, int =, ...int) -> int) take [0] yields releases { done() }
request value.drop[func(int) -> int](func(int) -> int) take [0] yields releases { done() }
request value.drop[func(int, int, int) -> int](func(int, int, int) -> int) take [0] yields releases { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.A.sum(Ctx, { A1(int), A2(int, int, Array[int]) }) -> (int) delta 1 { ok fault stop }
contract script.A.demo(Ctx) -> (int) delta 1 { ok fault stop }
contract forward.one(Ctx, &func(int, int =, ...int) -> int, int) -> (int) delta 0 { ok fault stop }
contract forward.three(Ctx, &func(int, int =, ...int) -> int, int, int, int) -> (int) delta 0 { ok fault stop }

script.A.sum(ctx: Ctx, args: { A1(int), A2(int, int, Array[int]) }) -> (int) {
    join {
        body(a_0: int, b_0: int, more_0: Array[int]) = return(scope s_0 {
            op[addInt](op[addInt](a_0, b_0) @L2_8_13, op[load array.size[int]](more_0) @L2_16_27) @L2_8_27
        })
    } in
    case args {
        A1(a_1) -> jump body(a_1, 10, op[ask array.new[int]](op[type int]() @ℓ) @ℓ)
        A2(a_2, b_2, more_2) -> jump body(a_2, b_2, more_2)
    }
}

script.A.demo(ctx: Ctx) -> (int) {
    let (f_0) = scope s_0 {
        op[ask func.new.script.A.sum]() @L4_53_56
    } in
    let (one_0) = scope s_1 {
        op[ask value.copy[func(int) -> int]](op[view func(int) -> int](op[borrow](f_0) @L5_29_30) @L5_29_30) @L5_29_30
    } in
    let (three_0) = scope s_2 {
        op[ask value.copy[func(int, int, int) -> int]](op[view func(int, int, int) -> int](op[borrow](f_0) @L6_41_42) @L6_41_42) @L6_41_42
    } in
    return(scope s_3 {
        op[addInt](op[value](ctx, one_0, 1) @L7_8_19, op[value](ctx, three_0, 1, 2, 3) @L7_22_41) @L7_8_41
    })
}

forward.one(ctx: Ctx, f: &func(int, int =, ...int) -> int, a1: int) -> (int) {
    op[value](ctx, f, op[make { A1(int), A2(int, int, Array[int]) } A1](a1) @ℓ) @ℓ
}

forward.three(ctx: Ctx, f: &func(int, int =, ...int) -> int, a1: int, a2: int, a3: int) -> (int) {
    let (more_0) = op[ask array.new[int]](op[type int]() @ℓ) @ℓ in
    seq(
        op[ask array.push[int]](more_0, a3) @ℓ,
        op[value](ctx, f, op[make { A1(int), A2(int, int, Array[int]) } A2](a1, a2, more_0) @ℓ) @ℓ
    )
}
