type Object = class
type RefCounted = class extends Object
type script.Item = class extends RefCounted bound
storage array.at[script.Item](Array[script.Item], int): script.Item shared pre inRange(#1, @array.size[script.Item](#0)) else IndexOutOfRange write pre @array.writable[script.Item](#0) else ReadOnly
storage array.size[script.Item](Array[script.Item]): int ro shared
storage array.writable[script.Item](Array[script.Item]): bool ro shared
storage member.script.Item.price(script.Item): int shared pre @rt.binding_live.script.Item(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Item(script.Item): bool ro shared empty BindingTerminated
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.IndexOutOfRange(Site) fails IndexOutOfRange { failed(Fault) fault }
request rt.fail.ReadOnly(Site) fails ReadOnly { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request value.copy[script.Item](script.Item) borrow [0] yields { done(script.Item) failed(Fault) fault }
request value.copy[Array[script.Item]](Array[script.Item]) borrow [0] { done(Array[script.Item]) }
request rt.release(RefCounted) take [0] yields releases { done() }
request value.drop[Array[script.Item]](Array[script.Item]) take [0] yields releases { done() }
contract script.A.total(Ctx, Array[script.Item]) -> (int) delta 1 { ok fault stop }

script.A.total(ctx: Ctx, items: Array[script.Item]) -> (int) {
    let (sum_0) = 0 in
    let (sum_9) = scope for_0 {
        let (src_0) = op[ask value.copy[Array[script.Item]]](items) @L3_13_18 in
        join {
            head(i_0: int, sum_1: int) = case op[ltInt](i_0, op[load array.size[script.Item]](src_0) @L3_4_18) @L3_4_18 {
                false() -> values(sum_1)
                true() -> join {
                    next(sum_3: int) = jump head(op[addInt](i_0, 1) @L3_4_18, sum_3)
                } in
                scope it_0 {
                    let (it_1) = op[ask value.copy[script.Item]](op[load array.at[script.Item]](src_0, i_0) @L3_8_10) @L3_8_10 in
                    case scope c_0 {
                        op[ltInt](op[load member.script.Item.price](it_1) @L4_11_19, 0) @L4_11_23
                    } {
                        true() -> jump leave(sum_1)
                        false() -> jump next(scope s_0 {
                            op[addInt](sum_1, op[load member.script.Item.price](it_1) @L6_15_23) @L6_8_23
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
