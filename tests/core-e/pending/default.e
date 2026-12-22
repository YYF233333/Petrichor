type Object = class
storage array.size[int](Array[int]): int ro shared
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request array.new[int](Type[int]) { done(Array[int]) }
request value.copy[Array[int]](Array[int]) borrow [0] { done(Array[int]) }
request value.drop[Array[int]](Array[int]) take [0] yields releases { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.A.extra(Ctx, Array[int]) -> (Array[int]) delta 1 { ok fault stop }
contract script.A.put(Ctx, { A1(Array[int]), A2(Array[int], Array[int]) }) -> (int) delta 1 { ok fault stop }
contract script.A.demo(Ctx, Array[int]) -> (int) delta 1 { ok fault stop }

script.A.extra(ctx: Ctx, near: Array[int]) -> (Array[int]) {
    return(scope s_0 {
        op[ask array.new[int]](op[type int]() @L2_8_10) @L2_8_10
    })
}

script.A.put(ctx: Ctx, args: { A1(Array[int]), A2(Array[int], Array[int]) }) -> (int) {
    join {
        body(into_0: Array[int], what_0: Array[int]) = return(scope s_1 {
            op[addInt](op[load array.size[int]](into_0) @L5_8_19, op[load array.size[int]](what_0) @L5_22_33) @L5_8_33
        })
    } in
    case args {
        A1(into_1) -> jump body(into_1, scope s_0 {
            op[direct script.A.extra](ctx, op[ask value.copy[Array[int]]](into_1) @L4_59_63) @L4_53_64
        })
        A2(into_2, what_1) -> jump body(into_2, what_1)
    }
}

script.A.demo(ctx: Ctx, xs: Array[int]) -> (int) {
    return(scope s_0 {
        op[direct script.A.put](ctx, op[make { A1(Array[int]), A2(Array[int], Array[int]) } A1](op[ask value.copy[Array[int]]](xs) @L8_12_14) @L8_8_15) @L8_8_15
    })
}
