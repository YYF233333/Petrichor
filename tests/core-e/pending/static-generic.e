type Object = class
type RefCounted = class extends Object
type script.Cache[X] = class extends RefCounted bound
storage static.script.Cache.hits(Type[script.Cache[int]]): int shared empty SlotEmpty
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request static.ensure[script.Cache[int]](Ctx, Type[script.Cache[int]]) yields { ready() failed(Fault) fault }
contract script.A.demo(Ctx) -> (int) delta 1 { ok fault stop }

script.A.demo(ctx: Ctx) -> (int) {
    seq(
        scope s_0 {
            let (rhs_0) = 1 in
            let (c_0) = op[type script.Cache[int]]() @L4_4_14 in
            seq(
                op[ask static.ensure[script.Cache[int]]](ctx, c_0) @L4_4_19,
                seq(
                    op[swapIn static.script.Cache.hits](c_0, op[addInt](op[load static.script.Cache.hits](c_0) @L4_4_19, rhs_0) @L4_4_24) @L4_4_24,
                    values()
                )
            )
        },
        return(scope s_1 {
            let (c_1) = op[type script.Cache[int]]() @L5_11_21 in
            seq(
                op[ask static.ensure[script.Cache[int]]](ctx, c_1) @L5_11_26,
                op[load static.script.Cache.hits](c_1) @L5_11_26
            )
        })
    )
}
