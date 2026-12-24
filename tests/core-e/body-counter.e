type Object = class
type MainLoop = class extends Object
type Node = class extends Object
type SceneTree = class extends MainLoop
type script.Counter = class extends Node bound
type Task[R] = class
storage member.script.Counter.count(script.Counter): int shared pre @rt.binding_live.script.Counter(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Counter(script.Counter): bool ro shared empty BindingTerminated
storage rt.object_alive(Object): bool ro shared
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.IntDivByZero(Site) fails IntDivByZero { failed(Fault) fault }
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request rt.fail.SignalSourceGone(Site) fails SignalSourceGone { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request task.start.script.Counter.tick(Ctx, script.Counter) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.detach(Task, script.Counter) borrow [0, 1] { done() failed(Fault) fault }
request task.release(Task) take [0] yields releases { done() }
request value.drop[Object](Object) take [0] yields releases { done() }
request task.wait_signal.SceneTree.process_frame(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request engine.call.Node.get_tree(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(SceneTree) null(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Counter.var.count(Ctx, script.Counter) -> (int) delta 1 { ok fault stop }
contract script.Counter.class.attach(Ctx, script.Counter) -> () ctx sync final { ok fault }
contract script.Counter.step(Ctx, script.Counter, int) -> (int) delta 1 { ok fault stop }
contract script.Counter.tick(Ctx, script.Counter) -> () ctx run final { ok fault stop }
contract script.Counter._ready(Ctx, script.Counter) -> () delta 1 { ok fault stop }
contract script.Counter.extends._ready(Ctx, script.Counter) -> () ctx sync final { ok fault }

script.Counter.var.count(ctx: Ctx, self: script.Counter) -> (int) {
    0
}

script.Counter.class.attach(ctx: Ctx, self: script.Counter) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.Counter.count](self, op[direct script.Counter.var.count](ctx, self) @count#init_0) @count#init_0,
            values()
        )
    }
}

script.Counter.step(ctx: Ctx, self: script.Counter, n_0: int) -> (int) {
    let (i_0) = 0 in
    let (acc_0) = 0 in
    let (acc_4) = join {
        head(i_1: int, acc_1: int) = case scope c_0 {
            op[ltInt](i_1, n_0) @step#func_6_0
        } {
            false() -> values(acc_1)
            true() -> let (acc_3) = join {
                next(acc_2: int) = values(acc_2)
            } in
            case scope c_1 {
                op[eqInt](op[modInt](i_1, 3) @step#func_13_0, 0) @step#func_12_0
            } {
                false() -> jump next(scope s_1 {
                    op[subInt](acc_1, 1) @step#func_25_0
                })
                true() -> jump next(scope s_0 {
                    op[addInt](acc_1, op[divInt](i_1, 2) @step#func_20_0) @step#func_18_0
                })
            } in
            jump head(scope s_2 {
                op[addInt](i_1, 1) @step#func_28_0
            }, acc_3)
        }
    } in
    jump head(i_0, acc_0) in
    seq(
        scope s_3 {
            op[swapIn member.script.Counter.count](self, op[addInt](op[load member.script.Counter.count](self) @step#func_32, acc_4) @step#func_31_0) @step#func_31
        },
        return(scope s_4 {
            op[load member.script.Counter.count](self) @step#func_35
        })
    )
}

script.Counter.tick(ctx: Ctx, self: script.Counter) -> () {
    seq(
        scope s_0 {
            await(op[ask task.wait_signal.SceneTree.process_frame](op[view Object](op[ask engine.call.Node.get_tree](op[view Node](self) @tick#func_5) @tick#func_5) @tick#func_3) @tick#func_3) @tick#func_2
        },
        scope s_1 {
            seq(
                case op[load rt.binding_live.script.Counter](self) @tick#func_10 {
                    false() -> fail @tick#func_10 (op[ask rt.fail.BindingTerminated](tick#func_10) @tick#func_10)
                    true() -> op[direct script.Counter.step](ctx, self, 10) @tick#func_10
                },
                values()
            )
        }
    )
}

script.Counter._ready(ctx: Ctx, self: script.Counter) -> () {
    scope s_0 {
        op[ask task.detach](op[view Task](op[ask task.start.script.Counter.tick](ctx, self) @_ready#func_4) @_ready#func_6, self) @_ready#func_6
    }
}

script.Counter.extends._ready(ctx: Ctx, self: script.Counter) -> () {
    op[direct script.Counter._ready](ctx, self) @ℓ
}
