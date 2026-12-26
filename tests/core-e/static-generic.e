type Task[R] = class
type Object = class
type RefCounted = class extends Object
type script.A.Cache[in.X._0] = class extends RefCounted bound
storage static.script.A.Cache.hits[int](Type[script.A.Cache[int]]): int shared empty SlotEmpty
storage static.script.A.Cache.hits[String](Type[script.A.Cache[String]]): int shared empty SlotEmpty
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request rt.ensure_class[script.A.Cache[int]](Ctx, Type[script.A.Cache[int]]) yields { ready() failed(Fault) fault }
request rt.ensure_class[script.A.Cache[String]](Ctx, Type[script.A.Cache[String]]) yields { ready() failed(Fault) fault }
contract script.A.func.demo(Ctx) -> (int) delta 1 { ok fault stop }

script.A.func.demo(ctx: Ctx) -> (int) {
    seq(
        scope s_0 {
            let (rhs_0) = 1 in
            let (c_0) = op[type script.A.Cache[int]]() @demo#func_4 in
            seq(
                op[ask rt.ensure_class[script.A.Cache[int]]](ctx, c_0) @demo#func_6,
                seq(
                    op[swapIn static.script.A.Cache.hits[int]](c_0, op[addInt](op[load static.script.A.Cache.hits[int]](c_0) @demo#func_6, rhs_0) @demo#func_1) @demo#func_1,
                    values()
                )
            )
        },
        return(scope s_1 {
            let (c_1) = op[type script.A.Cache[String]]() @demo#func_11 in
            seq(
                op[ask rt.ensure_class[script.A.Cache[String]]](ctx, c_1) @demo#func_13,
                op[load static.script.A.Cache.hits[String]](c_1) @demo#func_13
            )
        })
    )
}
