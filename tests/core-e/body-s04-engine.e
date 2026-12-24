type Object = class
type MainLoop = class extends Object
type Node = class extends Object
type SceneTree = class extends MainLoop
type script.EngineCalls = class extends Node bound
type Task[R] = class
storage rt.object_alive(Object): bool ro shared
storage rt.task_plan(Task): Reason ro shared
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request engine.call.Node.get_tree(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(SceneTree) null(Fault) fault }
request engine.call.Node.is_inside_tree(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(bool) }
request engine.call.Node.queue_free(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok() }
request engine.call.SceneTree.get_frame(SceneTree) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(int) }
contract script.EngineCalls.class.attach(Ctx, script.EngineCalls) -> () ctx sync final { ok fault }
contract script.EngineCalls.frame(Ctx, script.EngineCalls) -> (int) delta 1 { ok fault stop }
contract script.EngineCalls.ready_now(Ctx, script.EngineCalls) -> (bool) delta 1 { ok fault stop }

script.EngineCalls.class.attach(ctx: Ctx, self: script.EngineCalls) -> () {
    values()
}

script.EngineCalls.frame(ctx: Ctx, self: script.EngineCalls) -> (int) {
    return(scope s_0 {
        op[ask engine.call.SceneTree.get_frame](op[ask engine.call.Node.get_tree](op[view Node](self) @frame#func_4) @frame#func_4) @frame#func_6
    })
}

script.EngineCalls.ready_now(ctx: Ctx, self: script.EngineCalls) -> (bool) {
    seq(
        join {
            next() = values()
        } in
        case scope c_0 {
            op[ask engine.call.Node.is_inside_tree](op[view Node](self) @ready_now#func_5) @ready_now#func_5
        } {
            false() -> jump next()
            true() -> seq(
                scope s_0 {
                    op[ask engine.call.Node.queue_free](op[view Node](self) @ready_now#func_10) @ready_now#func_10
                },
                return(true)
            )
        },
        return(false)
    )
}
