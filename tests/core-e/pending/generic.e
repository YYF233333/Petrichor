type Task[R] = class
type Option[T] = { None(), Some(T) }
type Object = class
storage array.at[in.X._0](Array[in.X._0], int): in.X._0 shared pre inRange(#1, @array.size[in.X._0](#0)) else IndexOutOfRange write pre @array.writable[in.X._0](#0) else ReadOnly
storage array.size[in.X._0](Array[in.X._0]): int ro shared
storage array.writable[in.X._0](Array[in.X._0]): bool ro shared
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.IndexOutOfRange(Site) fails IndexOutOfRange { failed(Fault) fault }
request rt.fail.ReadOnly(Site) fails ReadOnly { failed(Fault) fault }
request value.copy[in.X._0](Type[in.X._0], in.X._0) borrow [1] { done(in.X._0) failed(Fault) fault }
request value.drop[Array[in.X._0]](Type[in.X._0], Array[in.X._0]) take [1] yields releases { done() }
request value.copy[Array[int]](Array[int]) borrow [0] { done(Array[int]) }
request value.drop[Array[int]](Array[int]) take [0] yields releases { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.A.func.first[in.X._0](Ctx, Type[in.X._0], Array[in.X._0]) -> (in.X._0?) delta 1 { ok fault stop }
contract script.A.func.demo(Ctx, Array[int]) -> (int) delta 1 { ok fault stop }
inst script.A.func.first[int](Ctx, Type[int], Array[int]) -> (int?)

script.A.func.first(ctx: Ctx, type_X: Type[in.X._0], items: Array[in.X._0]) -> (in.X._0?) {
    case scope c_0 {
        op[eqInt](op[load array.size[in.X._0]](items) @first#func_6, 0) @first#func_6
    } {
        true() -> return(op[make in.X._0? None]() @first#func_9)
        false() -> return(op[make in.X._0? Some](op[ask value.copy[in.X._0]](type_X, op[load array.at[in.X._0]](items, 0) @first#func_13) @first#func_13) @first#func_13)
    }
}

script.A.func.demo(ctx: Ctx, xs: Array[int]) -> (int) {
    return(scope s_0 {
        let (d_0) = -1 in
        case op[direct script.A.func.first[int]](ctx, op[type int]() @demo#func_3, op[ask value.copy[Array[int]]](xs) @demo#func_5) @demo#func_4 {
            None() -> d_0
            Some(x_0) -> x_0
        }
    })
}
