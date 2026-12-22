type Object = class
type Node = class extends Object
type script.A.Enemy = class extends Node bound
prim object.same(Object, Object) -> bool
storage rt.object_alive(Object): bool ro shared
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request value.drop[Object](Object) take [0] yields releases { done() }
request func.new.script.A.alive() enters script.A.alive { made(func(Object) -> bool) }
request func.new.script.A.same() enters script.A.same { made(func(script.A.Enemy) -> script.A.Enemy) }
request value.drop[func(script.A.Enemy) -> bool](func(script.A.Enemy) -> bool) take [0] yields releases { done() }
request value.drop[func(script.A.Enemy) -> Object](func(script.A.Enemy) -> Object) take [0] yields releases { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.A.alive(Ctx, Object) -> (bool) delta 1 { ok fault stop }
contract script.A.same(Ctx, script.A.Enemy) -> (script.A.Enemy) delta 1 { ok fault stop }
contract script.A.demo(Ctx, script.A.Enemy) -> (bool) delta 1 { ok fault stop }

script.A.alive(ctx: Ctx, o: Object) -> (bool) {
    return(scope s_0 {
        op[load rt.object_alive](o) @alive#func_4
    })
}

script.A.same(ctx: Ctx, e: script.A.Enemy) -> (script.A.Enemy) {
    return(e)
}

script.A.demo(ctx: Ctx, e: script.A.Enemy) -> (bool) {
    let (test_0) = scope s_0 {
        op[view func(script.A.Enemy) -> bool](op[ask func.new.script.A.alive]() @demo#func_7) @demo#func_7
    } in
    let (make_0) = scope s_1 {
        op[view func(script.A.Enemy) -> Object](op[ask func.new.script.A.same]() @demo#func_14) @demo#func_14
    } in
    let (o_0) = scope s_2 {
        op[value](ctx, make_0, e) @demo#func_19
    } in
    return(scope s_3 {
        case op[value](ctx, test_0, e) @demo#func_26 {
            false() -> false
            true() -> op[object.same](o_0, op[view Object](e) @demo#func_30) @demo#func_28_0
        }
    })
}
