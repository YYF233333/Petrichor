type Object = class
type RefCounted = class extends Object
type script.Item = class extends RefCounted bound
type script.Order = { Idle(), Give(item: script.Item, count: int) }
storage member.script.Item.rare(script.Item): bool shared pre @rt.binding_live.script.Item(#0) else BindingTerminated empty SlotEmpty
storage member.script.Item.price(script.Item): int shared pre @rt.binding_live.script.Item(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Item(script.Item): bool ro shared empty BindingTerminated
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request rt.fail.NoMatch(Site) fails NoMatch { failed(Fault) fault }
request value.copy[script.Item](script.Item) borrow [0] yields { done(script.Item) failed(Fault) fault }
request rt.release(RefCounted) take [0] yields releases { done() }
request value.drop[script.Order](script.Order) take [0] yields releases { done() }
contract script.A.worth(Ctx, script.Order) -> (int) delta 1 { ok fault stop }

script.A.worth(ctx: Ctx, o: script.Order) -> (int) {
    join {
        next1() = case op[borrow](o) @L4_10_11 {
            Give(i_1, c_1) -> case op[eqInt](c_1, 0) @L7_27_28 {
                true() -> jump zero()
                false() -> jump next2()
            }
            Idle() -> jump next2()
        }
        next2() = case op[borrow](o) @L4_10_11 {
            Idle() -> jump zero()
            Give(i_2, c_2) -> jump next3()
        }
        next3() = case op[borrow](o) @L4_10_11 {
            Give(i_3, c_3) -> scope arm_2 {
                let (item_1) = op[ask value.copy[script.Item]](i_3) @L9_19_27 in
                return(scope s_2 {
                    op[load member.script.Item.price](item_1) @L10_19_29
                })
            }
            Idle() -> fail @L4_4_9 (op[ask rt.fail.NoMatch](L4_4_9) @L4_4_9)
        }
        zero() = return(0)
    } in
    case op[borrow](o) @L4_10_11 {
        Give(i_0, c_0) -> scope arm_0 {
            let (item_0) = op[ask value.copy[script.Item]](i_0) @L5_19_27 in
            case scope g_0 {
                op[load member.script.Item.rare](item_0) @L5_50_59
            } {
                true() -> return(scope s_1 {
                    op[mulInt](op[load member.script.Item.price](item_0) @L6_19_29, c_0) @L6_19_37
                })
                false() -> jump next1()
            }
        }
        Idle() -> jump next1()
    }
}
