type Object = class
type MainLoop = class extends Object
type Node = class extends Object
type SceneTree = class extends MainLoop
type script.Tasks = class extends Node bound
type Task[R] = class
storage rt.object_alive(Object): bool ro shared
storage rt.task_plan(Task): Reason ro shared
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request rt.fail.SignalSourceGone(Site) fails SignalSourceGone { failed(Fault) fault }
request task.start.script.Tasks.first_node(Ctx, script.Tasks) borrow [1] yields { started(Task[Node]) failed(Fault) fault }
request task.start.script.Tasks.wait_frames(Ctx, script.Tasks) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.detach(Task, script.Tasks) borrow [0, 1] { done() failed(Fault) fault }
request task.release(Task) take [0] yields releases { done() }
request task.wait_signal.SceneTree.node_added(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[Node]) failed(Fault) fault }
request task.wait_signal.SceneTree.process_frame(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request engine.call.Node.get_tree(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(SceneTree) null(Fault) fault }
contract script.Tasks.class.new(Ctx, script.Tasks) -> () ctx sync final { ok fault }
contract script.Tasks.wait_frames(Ctx, script.Tasks) -> () ctx run final { ok fault stop }
contract script.Tasks.first_node(Ctx, script.Tasks) -> (Node) ctx run final { ok fault stop }
contract script.Tasks.start(Ctx, script.Tasks) -> () delta 1 { ok fault stop }

script.Tasks.class.new(ctx: Ctx, self: script.Tasks) -> () {
    values()
}

script.Tasks.wait_frames(ctx: Ctx, self: script.Tasks) -> () {
    seq(
        scope s_0 {
            await(op[ask task.wait_signal.SceneTree.process_frame](op[view Object](op[ask engine.call.Node.get_tree](op[view Node](self) @L0_3_6) @L0_3_6) @L0_3_8) @L0_3_8) @L0_2_8
        },
        let (tree_0) = scope s_1 {
            op[ask engine.call.Node.get_tree](op[view Node](self) @L0_13_16) @L0_13_16
        } in
        scope s_2 {
            seq(
                await(op[ask task.wait_signal.SceneTree.process_frame](op[view Object](tree_0) @L0_18_21) @L0_18_21) @L0_17_21,
                values()
            )
        }
    )
}

script.Tasks.first_node(ctx: Ctx, self: script.Tasks) -> (Node) {
    let (added_0) = scope s_0 {
        await(op[ask task.wait_signal.SceneTree.node_added](op[view Object](op[ask engine.call.Node.get_tree](op[view Node](self) @L0_7_10) @L0_7_10) @L0_7_12) @L0_7_12) @L0_6_12
    } in
    return(added_0)
}

script.Tasks.start(ctx: Ctx, self: script.Tasks) -> () {
    seq(
        scope s_0 {
            op[ask task.detach](op[view Task](op[ask task.start.script.Tasks.wait_frames](ctx, self) @L0_2_5) @L0_2_9, self) @L0_2_9
        },
        let (t_0) = scope s_1 {
            op[ask task.start.script.Tasks.first_node](ctx, self) @L0_14_17
        } in
        scope s_2 {
            op[ask task.detach](op[view Task](t_0) @L0_18_23, self) @L0_18_23
        }
    )
}
