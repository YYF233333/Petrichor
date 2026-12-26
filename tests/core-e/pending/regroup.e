type Task[R] = class
type Object = class
storage array.size[int](Array[int]): int ro shared
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request array.of[int](Seg[int]) take [0] { done(Array[int]) }
request value.drop[Seg[int]](Seg[int]) take [0] yields releases { done() }
request value.drop[Array[int]](Array[int]) take [0] yields releases { done() }
request value.drop[{ A1(int), A2(int, int, Seg[int]) }]({ A1(int), A2(int, int, Seg[int]) }) take [0] yields releases { done() }
request func.new.script.A.func.sum() enters script.A.func.sum { made(func(int, int =, ...int) -> int) }
request value.copy[func(int) -> int](func(int) -> int) borrow [0] { done(func(int) -> int) }
request value.copy[func(int, int, int) -> int](func(int, int, int) -> int) borrow [0] { done(func(int, int, int) -> int) }
request value.drop[func(int, int =, ...int) -> int](func(int, int =, ...int) -> int) take [0] yields releases { done() }
request value.drop[func(int) -> int](func(int) -> int) take [0] yields releases { done() }
request value.drop[func(int, int, int) -> int](func(int, int, int) -> int) take [0] yields releases { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.A.func.sum(Ctx, { A1(int), A2(int, int, Seg[int]) }) -> (int) delta 1 { ok fault stop }
contract script.A.func.demo(Ctx) -> (int) delta 1 { ok fault stop }

script.A.func.sum(ctx: Ctx, args: { A1(int), A2(int, int, Seg[int]) }) -> (int) {
    join {
        body(a_0: int, b_0: int, more_0: Array[int] at args) = return(scope s_0 {
            op[addInt](op[addInt](a_0, b_0) @sum#func_2_0, op[load array.size[int]](more_0) @sum#func_8) @sum#func_2_1
        })
    } in
    case args {
        A1(a_1) -> jump body(a_1, 10, op[ask array.of[int]](op[make Seg[int]]() @ℓ) @ℓ)
        A2(a_2, b_2, more_2) -> jump body(a_2, b_2, op[ask array.of[int]](more_2) @ℓ)
    }
}

script.A.func.demo(ctx: Ctx) -> (int) {
    let (f_0) = scope s_0 {
        op[ask func.new.script.A.func.sum]() @demo#func_12
    } in
    let (one_0) = scope s_1 {
        op[ask value.copy[func(int) -> int]](op[view func(int) -> int](op[borrow](f_0) @demo#func_19) @demo#func_19) @demo#func_19
    } in
    let (three_0) = scope s_2 {
        op[ask value.copy[func(int, int, int) -> int]](op[view func(int, int, int) -> int](op[borrow](f_0) @demo#func_30) @demo#func_30) @demo#func_30
    } in
    return(scope s_3 {
        op[addInt](op[value](ctx, one_0, 1) @demo#func_36, op[value](ctx, three_0, 1, 2, 3) @demo#func_41) @demo#func_32_0
    })
}
