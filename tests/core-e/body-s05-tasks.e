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
request value.drop[Object](Object) take [0] yields releases { done() }
request task.wait_signal.SceneTree.node_added(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[Node]) failed(Fault) fault }
request task.wait_signal.SceneTree.process_frame(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request engine.call.Node.get_tree(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(SceneTree) null(Fault) fault }
contract script.Tasks.class.attach(Ctx, script.Tasks) -> () ctx sync final { ok fault }
contract script.Tasks.wait_frames(Ctx, script.Tasks) -> () ctx run final { ok fault stop }
contract script.Tasks.first_node(Ctx, script.Tasks) -> (Node) ctx run final { ok fault stop }
contract script.Tasks.start(Ctx, script.Tasks) -> () delta 1 { ok fault stop }

script.Tasks.class.attach(ctx: Ctx, self: script.Tasks) -> () {
    values()
}

script.Tasks.wait_frames(ctx: Ctx, self: script.Tasks) -> () {
    seq(
        scope s_0 {
            await(op[ask task.wait_signal.SceneTree.process_frame](op[view Object](op[ask engine.call.Node.get_tree](op[view Node](self) @wait_frames#func_5) @wait_frames#func_5) @wait_frames#func_3) @wait_frames#func_3) @wait_frames#func_2
        },
        let (tree_0) = scope s_1 {
            op[ask engine.call.Node.get_tree](op[view Node](self) @wait_frames#func_10) @wait_frames#func_10
        } in
        scope s_2 {
            seq(
                await(op[ask task.wait_signal.SceneTree.process_frame](op[view Object](tree_0) @wait_frames#func_13) @wait_frames#func_13) @wait_frames#func_12,
                values()
            )
        }
    )
}

script.Tasks.first_node(ctx: Ctx, self: script.Tasks) -> (Node) {
    let (added_0) = scope s_0 {
        await(op[ask task.wait_signal.SceneTree.node_added](op[view Object](op[ask engine.call.Node.get_tree](op[view Node](self) @first_node#func_5) @first_node#func_5) @first_node#func_3) @first_node#func_3) @first_node#func_2
    } in
    return(added_0)
}

script.Tasks.start(ctx: Ctx, self: script.Tasks) -> () {
    seq(
        scope s_0 {
            op[ask task.detach](op[view Task](op[ask task.start.script.Tasks.wait_frames](ctx, self) @start#func_4) @start#func_6, self) @start#func_6
        },
        let (t_0) = scope s_1 {
            op[ask task.start.script.Tasks.first_node](ctx, self) @start#func_10
        } in
        scope s_2 {
            op[ask task.detach](op[view Task](t_0) @start#func_15, self) @start#func_15
        }
    )
}
