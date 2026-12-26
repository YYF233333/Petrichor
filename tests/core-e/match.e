type Task[R] = class
type Object = class
type RefCounted = class extends Object
type script.A.Item = class extends RefCounted bound
type script.A.Order = { Idle(), Give(item: script.A.Item, count: int) }
storage member.script.A.Item.rare(script.A.Item): bool shared pre @rt.binding_live.script.A.Item(#0) else BindingTerminated empty SlotEmpty
storage member.script.A.Item.price(script.A.Item): int shared pre @rt.binding_live.script.A.Item(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.A.Item(script.A.Item): bool ro shared empty BindingTerminated
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request rt.fail.NoMatch(Site) fails NoMatch { failed(Fault) fault }
request value.copy[script.A.Item](script.A.Item) borrow [0] { done(script.A.Item) failed(Fault) fault }
request rt.release(RefCounted) take [0] yields releases { done() }
request value.drop[script.A.Order](script.A.Order) take [0] yields releases { done() }
contract script.A.func.worth(Ctx, script.A.Order) -> (int) delta 1 { ok fault stop }

script.A.func.worth(ctx: Ctx, o: script.A.Order) -> (int) {
    join {
        next1() = case op[borrow](o) @worth#func_2 {
            Give(i_1, c_1) -> case op[eqInt](c_1, 0) @worth#func_23 {
                true() -> jump zero()
                false() -> jump next2()
            }
            Idle() -> jump next2()
        }
        next2() = case op[borrow](o) @worth#func_2 {
            Idle() -> jump zero()
            Give(i_2, c_2) -> jump next3()
        }
        next3() = case op[borrow](o) @worth#func_2 {
            Give(i_3, c_3) -> scope arm_2 {
                let (item_1) = op[ask value.copy[script.A.Item]](i_3) @worth#func_36 in
                return(scope s_2 {
                    op[load member.script.A.Item.price](item_1) @worth#func_42
                })
            }
            Idle() -> fail @worth#func_1 (op[ask rt.fail.NoMatch](worth#func_1) @worth#func_1)
        }
        zero() = return(0)
    } in
    case op[borrow](o) @worth#func_2 {
        Give(i_0, c_0) -> scope arm_0 {
            let (item_0) = op[ask value.copy[script.A.Item]](i_0) @worth#func_7 in
            case scope g_0 {
                op[load member.script.A.Item.rare](item_0) @worth#func_11
            } {
                true() -> return(scope s_1 {
                    op[mulInt](op[load member.script.A.Item.price](item_0) @worth#func_17, c_0) @worth#func_14_0
                })
                false() -> jump next1()
            }
        }
        Idle() -> jump next1()
    }
}
