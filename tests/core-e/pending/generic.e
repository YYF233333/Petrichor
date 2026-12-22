type Object = class
storage array.at[X](Array[X], int): X shared pre inRange(#1, @array.size[X](#0)) else IndexOutOfRange write pre @array.writable[X](#0) else ReadOnly
storage array.size[X](Array[X]): int ro shared
storage array.writable[X](Array[X]): bool ro shared
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.IndexOutOfRange(Site) fails IndexOutOfRange { failed(Fault) fault }
request rt.fail.ReadOnly(Site) fails ReadOnly { failed(Fault) fault }
request value.copy[X](Type[X], X) borrow [1] yields { done(X) failed(Fault) fault }
request value.drop[Array[X]](Type[X], Array[X]) take [1] yields releases { done() }
request value.copy[Array[int]](Array[int]) borrow [0] { done(Array[int]) }
request value.drop[Array[int]](Array[int]) take [0] yields releases { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.A.first[X](Ctx, Type[X], Array[X]) -> (X?) delta 1 { ok fault stop }
contract script.A.demo(Ctx, Array[int]) -> (int) delta 1 { ok fault stop }
inst script.A.first[int](Ctx, Type[int], Array[int]) -> (int?)

script.A.first(ctx: Ctx, type_X: Type[X], items: Array[X]) -> (X?) {
    case scope c_0 {
        op[eqInt](op[load array.size[X]](items) @first#func_6, 0) @first#func_6
    } {
        true() -> return(op[make X? None]() @first#func_9)
        false() -> return(op[make X? Some](op[ask value.copy[X]](type_X, op[load array.at[X]](items, 0) @first#func_13) @first#func_13) @first#func_13)
    }
}

script.A.demo(ctx: Ctx, xs: Array[int]) -> (int) {
    return(scope s_0 {
        let (d_0) = -1 in
        case op[direct script.A.first[int]](ctx, op[type int]() @demo#func_3, op[ask value.copy[Array[int]]](xs) @demo#func_5) @demo#func_4 {
            None() -> d_0
            Some(x_0) -> x_0
        }
    })
}
