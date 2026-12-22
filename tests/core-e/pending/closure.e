type Object = class
storage array.size[int](Array[int]): int ro shared
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request array.new[int](Type[int]) { done(Array[int]) }
request value.copy[Array[int]](Array[int]) borrow [0] { done(Array[int]) }
request value.drop[Array[int]](Array[int]) take [0] yields releases { done() }
request value.drop[func() -> int](func() -> int) take [0] yields releases { done() }
request func.new.script.A.lambda_0(Array[int], int) take [0] enters script.A.lambda_0 { made(func() -> int) }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.A.lambda_0(Ctx, &Array[int], int) -> (int) delta 1 { ok fault stop }
contract script.A.watch(Ctx, Array[int]) -> (func() -> int) delta 1 { ok fault stop }
contract script.A.run(Ctx, Array[int]) -> (int) delta 1 { ok fault stop }

script.A.lambda_0(ctx: Ctx, items: &Array[int], count: int) -> (int) {
    return(scope s_0 {
        op[addInt](op[load array.size[int]](items) @L3_36_48, count) @L3_36_56
    })
}

script.A.watch(ctx: Ctx, items_0: Array[int]) -> (func() -> int) {
    let (count_0) = 1 in
    let (f_0) = scope s_0 {
        op[ask func.new.script.A.lambda_0](op[ask value.copy[Array[int]]](items_0) @L3_36_41, count_0) @L3_13_56
    } in
    let (items_1) = replace(items_0, scope s_1 {
        op[ask array.new[int]](op[type int]() @L4_12_14) @L4_12_14
    }) in
    let (count_1) = 5 in
    return(f_0)
}

script.A.run(ctx: Ctx, items: Array[int]) -> (int) {
    return(scope s_0 {
        let (f_0) = op[direct script.A.watch](ctx, op[ask value.copy[Array[int]]](items) @L9_17_22) @L9_11_23 in
        op[value](ctx, f_0) @L9_11_30
    })
}
