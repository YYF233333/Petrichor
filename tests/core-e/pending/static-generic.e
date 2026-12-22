type Object = class
type RefCounted = class extends Object
type script.A.Cache[X] = class extends RefCounted bound
storage static.script.A.Cache.hits[int](Type[script.A.Cache[int]]): int shared empty SlotEmpty
storage static.script.A.Cache.hits[String](Type[script.A.Cache[String]]): int shared empty SlotEmpty
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request static.ensure[script.A.Cache[int]](Ctx, Type[script.A.Cache[int]]) yields { ready() failed(Fault) fault }
request static.ensure[script.A.Cache[String]](Ctx, Type[script.A.Cache[String]]) yields { ready() failed(Fault) fault }
contract script.A.demo(Ctx) -> (int) delta 1 { ok fault stop }

script.A.demo(ctx: Ctx) -> (int) {
    seq(
        scope s_0 {
            let (rhs_0) = 1 in
            let (c_0) = op[type script.A.Cache[int]]() @L4_1_11 in
            seq(
                op[ask static.ensure[script.A.Cache[int]]](ctx, c_0) @L4_1_16,
                seq(
                    op[swapIn static.script.A.Cache.hits[int]](c_0, op[addInt](op[load static.script.A.Cache.hits[int]](c_0) @L4_1_16, rhs_0) @L4_1_21) @L4_1_21,
                    values()
                )
            )
        },
        return(scope s_1 {
            let (c_1) = op[type script.A.Cache[String]]() @L5_8_21 in
            seq(
                op[ask static.ensure[script.A.Cache[String]]](ctx, c_1) @L5_8_26,
                op[load static.script.A.Cache.hits[String]](c_1) @L5_8_26
            )
        })
    )
}
