type Task[R] = class
type Object = class
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request func.static.script.A.func.mix() enters script.A.func.mix { made(func(int, int =, ...int) -> int) }
request func.new.script.A.func.demo.as._0(func(int, int =, ...int) -> int, int) take [0] enters script.A.func.demo.as._0 { made(func(int) -> int) }
request value.drop[func(int) -> int](func(int) -> int) take [0] yields releases { done() }
request array.of[int](Seg[int]) take [0] { done(Array[int]) }
request value.drop[Seg[int]](Seg[int]) take [0] yields releases { done() }
request value.drop[Array[int]](Array[int]) take [0] yields releases { done() }
request value.drop[{ A1(int), A2(int, int, Seg[int]) }]({ A1(int), A2(int, int, Seg[int]) }) take [0] yields releases { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.A.func.mix(Ctx, { A1(int), A2(int, int, Seg[int]) }) -> (int) delta 1 { ok fault stop }
contract script.A.func.demo.as._0(Ctx, &func(int, int =, ...int) -> int, int, int) -> (int) delta 0 { ok fault stop }
contract script.A.func.demo(Ctx) -> (int) delta 1 { ok fault stop }

script.A.func.mix(ctx: Ctx, args: { A1(int), A2(int, int, Seg[int]) }) -> (int) {
    join {
        body(a_0: int, b_0: int, more_0: Array[int] at args) = return(scope s_0 {
            op[subInt](a_0, b_0) @mix#func_2_0
        })
    } in
    case args {
        A1(a_1) -> jump body(a_1, 1, op[ask array.of[int]](op[make Seg[int]]() @ℓ) @ℓ)
        A2(a_2, b_2, more_2) -> jump body(a_2, b_2, op[ask array.of[int]](more_2) @ℓ)
    }
}

script.A.func.demo.as._0(ctx: Ctx, f: &func(int, int =, ...int) -> int, b1: int, a1: int) -> (int) {
    op[value](ctx, f, op[make { A1(int), A2(int, int, Seg[int]) } A2](a1, b1, op[make Seg[int]]() @ℓ) @ℓ) @ℓ
}

script.A.func.demo(ctx: Ctx) -> (int) {
    let (g_0) = scope s_0 {
        op[ask func.new.script.A.func.demo.as._0](op[ask func.static.script.A.func.mix]() @demo#func_8, 4) @demo#func_10
    } in
    return(scope s_1 {
        op[value](ctx, g_0, 10) @demo#func_16
    })
}
