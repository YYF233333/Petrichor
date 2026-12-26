type Task[R] = class
type Object = class
storage array.size[int](Array[int]): int ro shared
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request array.new[int](Type[int]) { done(Array[int]) }
request value.copy[Array[int]](Array[int]) borrow [0] { done(Array[int]) }
request value.drop[Array[int]](Array[int]) take [0] yields releases { done() }
request value.drop[{ A1(Array[int]), A2(Array[int], Array[int]) }]({ A1(Array[int]), A2(Array[int], Array[int]) }) take [0] yields releases { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.A.func.extra(Ctx, Array[int]) -> (Array[int]) delta 1 { ok fault stop }
contract script.A.func.put(Ctx, { A1(Array[int]), A2(Array[int], Array[int]) }) -> (int) delta 1 { ok fault stop }
contract script.A.func.demo(Ctx, Array[int]) -> (int) delta 1 { ok fault stop }

script.A.func.extra(ctx: Ctx, near: Array[int]) -> (Array[int]) {
    return(scope s_0 {
        op[ask array.new[int]](op[type int]() @extra#func_2) @extra#func_2
    })
}

script.A.func.put(ctx: Ctx, args: { A1(Array[int]), A2(Array[int], Array[int]) }) -> (int) {
    join {
        body(into_0: Array[int] at args, what_0: Array[int]) = return(scope s_1 {
            op[addInt](op[load array.size[int]](into_0) @put#func_6, op[load array.size[int]](what_0) @put#func_10) @put#func_2_0
        })
    } in
    case args {
        A1(into_1) -> jump body(into_1, scope s_0 {
            op[direct script.A.func.extra](ctx, op[ask value.copy[Array[int]]](into_1) @put#default1_3) @put#default1_2
        })
        A2(into_2, what_1) -> jump body(into_2, what_1)
    }
}

script.A.func.demo(ctx: Ctx, xs: Array[int]) -> (int) {
    return(scope s_0 {
        op[direct script.A.func.put](ctx, op[make { A1(Array[int]), A2(Array[int], Array[int]) } A1](op[ask value.copy[Array[int]]](xs) @demo#func_5) @demo#func_4) @demo#func_4
    })
}
