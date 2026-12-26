type Task[R] = class
type Object = class
type RefCounted = class extends Object
type script.A.Item = class extends RefCounted bound
storage array.at[script.A.Item](Array[script.A.Item], int): script.A.Item shared pre inRange(#1, @array.size[script.A.Item](#0)) else IndexOutOfRange write pre @array.writable[script.A.Item](#0) else ReadOnly empty ElementType
storage array.size[script.A.Item](Array[script.A.Item]): int ro shared
storage array.writable[script.A.Item](Array[script.A.Item]): bool ro shared
storage member.script.A.Item.price(script.A.Item): int shared pre @rt.binding_live.script.A.Item(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.A.Item(script.A.Item): bool ro shared empty BindingTerminated
request rt.fail.ElementType(Site) fails ElementType { failed(Fault) fault }
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.IndexOutOfRange(Site) fails IndexOutOfRange { failed(Fault) fault }
request rt.fail.ReadOnly(Site) fails ReadOnly { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request value.copy[script.A.Item](script.A.Item) borrow [0] { done(script.A.Item) failed(Fault) fault }
request value.copy[Array[script.A.Item]](Array[script.A.Item]) borrow [0] { done(Array[script.A.Item]) }
request rt.release(RefCounted) take [0] yields releases { done() }
request value.drop[Array[script.A.Item]](Array[script.A.Item]) take [0] yields releases { done() }
contract script.A.func.total(Ctx, Array[script.A.Item]) -> (int) delta 1 { ok fault stop }

script.A.func.total(ctx: Ctx, items: Array[script.A.Item]) -> (int) {
    let (sum_0) = 0 in
    let (sum_9) = scope for_0 {
        let (src_0) = op[ask value.copy[Array[script.A.Item]]](items) @total#func_4 in
        join {
            head(i_0: int, sum_1: int) = case op[ltInt](i_0, op[load array.size[script.A.Item]](src_0) @total#func_3) @total#func_3 {
                false() -> values(sum_1)
                true() -> join {
                    next(sum_3: int) = jump head(op[addInt](i_0, 1) @total#func_3, sum_3)
                } in
                scope it_0 {
                    let (it_1) = op[ask value.copy[script.A.Item]](op[load array.at[script.A.Item]](src_0, i_0) @total#func_3_name) @total#func_3_name in
                    case scope c_0 {
                        op[ltInt](op[load member.script.A.Item.price](it_1) @total#func_11, 0) @total#func_8_0
                    } {
                        true() -> jump leave(sum_1)
                        false() -> jump next(scope s_0 {
                            op[addInt](sum_1, op[load member.script.A.Item.price](it_1) @total#func_19) @total#func_15
                        })
                    }
                }
            }
            leave(sum_2: int) = values(sum_2)
        } in
        jump head(0, sum_0)
    } in
    return(sum_9)
}
