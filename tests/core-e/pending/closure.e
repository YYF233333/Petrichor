type Task[R] = class
type Object = class
storage array.size[int](Array[int]): int ro shared
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request array.new[int](Type[int]) { done(Array[int]) }
request value.copy[Array[int]](Array[int]) borrow [0] { done(Array[int]) }
request value.drop[Array[int]](Array[int]) take [0] yields releases { done() }
request value.drop[func() -> int](func() -> int) take [0] yields releases { done() }
request func.new.script.A.func.watch.in._0(Array[int], int) take [0] enters script.A.func.watch.in._0 { made(func() -> int) }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.A.func.watch.in._0(Ctx, &Array[int], int) -> (int) delta 1 { ok fault stop }
contract script.A.func.watch(Ctx, Array[int]) -> (func() -> int) delta 1 { ok fault stop }
contract script.A.func.run(Ctx, Array[int]) -> (int) delta 1 { ok fault stop }

script.A.func.watch.in._0(ctx: Ctx, items: &Array[int], count: int) -> (int) {
    return(scope s_0 {
        op[addInt](op[load array.size[int]](items) @watch#func_13, count) @watch#func_9_0
    })
}

script.A.func.watch(ctx: Ctx, items_0: Array[int]) -> (func() -> int) {
    let (count_0) = 1 in
    let (f_0) = scope s_0 {
        op[ask func.new.script.A.func.watch.in._0](op[ask value.copy[Array[int]]](items_0) @watch#func_11, count_0) @watch#func_4
    } in
    let (items_1) = replace(items_0, scope s_1 {
        op[ask array.new[int]](op[type int]() @watch#func_17) @watch#func_17
    }) in
    let (count_1) = 5 in
    return(f_0)
}

script.A.func.run(ctx: Ctx, items: Array[int]) -> (int) {
    return(scope s_0 {
        let (f_0) = op[direct script.A.func.watch](ctx, op[ask value.copy[Array[int]]](items) @run#func_5) @run#func_4 in
        op[value](ctx, f_0) @run#func_7
    })
}
