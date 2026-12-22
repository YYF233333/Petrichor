type Object = class
type Node = class extends Object
type script.A = class extends Node bound
storage rt.object_alive(Object): bool ro shared
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request value.copy[String](String) borrow [0] { done(String) }
request value.drop[String](String) take [0] releases { done() }
request text.concat(String, String) borrow [0, 1] { done(String) }
request engine.call.Node.is_in_group(Node, StringName) borrow [0, 1] yields pre @rt.object_alive(#0) else ObjectFreed { ok(bool) }
request engine.call.Node.has_node(Node, NodePath) borrow [0, 1] yields pre @rt.object_alive(#0) else ObjectFreed { ok(bool) }
call direct pre depthOk(@rt.depth()) else CallDepth
contract value.text[X](Ctx, Type[X], &X) -> (String) delta 0 { ok fault stop }
contract script.A.label(Ctx, int) -> (String) delta 1 { ok fault stop }
contract script.A.known(Ctx, script.A) -> (bool) delta 1 { ok fault stop }
inst value.text[int](Ctx, Type[int], &int) -> (String)

script.A.label(ctx: Ctx, n: int) -> (String) {
    let (s_0) = scope s_0 {
        op[ask value.copy[String]]("hp:\t\"") @L2_13_22
    } in
    let (s_1) = replace(s_0, scope s_1 {
        op[ask text.concat](s_0, op[direct value.text[int]](ctx, op[type int]() @L3_9_15, n) @L3_9_15) @L3_4_15
    }) in
    return(s_1)
}

script.A.known(ctx: Ctx, self: script.A) -> (bool) {
    return(scope s_0 {
        case op[ask engine.call.Node.is_in_group](op[view Node](self) @L6_11_22, &"foes") @L6_11_32 {
            false() -> false
            true() -> op[ask engine.call.Node.has_node](op[view Node](self) @L6_37_45, ^"UI/Bar") @L6_37_56
        }
    })
}
