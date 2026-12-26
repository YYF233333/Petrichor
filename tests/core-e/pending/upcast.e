type Task[R] = class
type Object = class
type Node = class extends Object
type script.A.Enemy = class extends Node bound
prim handle.same[func() -> Node](func() -> Node, func() -> Node) -> bool
storage rt.object_alive(Object): bool ro shared
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request engine.call.Node.is_inside_tree(Node) yields pre @rt.object_alive(#0) else ObjectFreed { ok(bool) }
request func.new.script.A.func.pick.in._0(script.A.Enemy) enters script.A.func.pick.in._0 { made(func() -> script.A.Enemy) }
request func.new.script.A.func.inside() enters script.A.func.inside { made(func(Node) -> bool) }
request value.copy[func() -> Node](func() -> Node) borrow [0] { done(func() -> Node) }
request value.drop[func() -> script.A.Enemy](func() -> script.A.Enemy) take [0] yields releases { done() }
request value.drop[func() -> Node](func() -> Node) take [0] yields releases { done() }
request value.drop[func(script.A.Enemy) -> bool](func(script.A.Enemy) -> bool) take [0] yields releases { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.A.func.pick.in._0(Ctx, script.A.Enemy) -> (script.A.Enemy) delta 1 { ok fault stop }
contract script.A.func.inside(Ctx, Node) -> (bool) delta 1 { ok fault stop }
contract script.A.func.pick(Ctx, script.A.Enemy) -> (bool) delta 1 { ok fault stop }

script.A.func.pick.in._0(ctx: Ctx, e: script.A.Enemy) -> (script.A.Enemy) {
    return(e)
}

script.A.func.inside(ctx: Ctx, n: Node) -> (bool) {
    return(scope s_0 {
        op[ask engine.call.Node.is_inside_tree](n) @inside#func_5
    })
}

script.A.func.pick(ctx: Ctx, e: script.A.Enemy) -> (bool) {
    let (make_0) = scope s_0 {
        op[ask func.new.script.A.func.pick.in._0](e) @pick#func_5
    } in
    let (any_0) = scope s_1 {
        op[ask value.copy[func() -> Node]](op[view func() -> Node](op[borrow](make_0) @pick#func_15) @pick#func_15) @pick#func_15
    } in
    let (test_0) = scope s_2 {
        op[view func(script.A.Enemy) -> bool](op[ask func.new.script.A.func.inside]() @pick#func_22) @pick#func_22
    } in
    return(scope s_3 {
        case op[handle.same[func() -> Node]](any_0, op[view func() -> Node](op[borrow](make_0) @pick#func_27) @pick#func_27) @pick#func_25_0 {
            false() -> false
            true() -> case op[value](ctx, test_0, e) @pick#func_31 {
                false() -> false
                true() -> op[ask engine.call.Node.is_inside_tree](op[value](ctx, any_0) @pick#func_36) @pick#func_38
            }
        }
    })
}
