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
request task.wait_signal.SceneTree.process_frame(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request engine.call.Node.get_tree(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(SceneTree) null(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Counter.var.count(Ctx, script.Counter) -> (int) delta 1 { ok fault stop }
contract script.Counter.class.new(Ctx, script.Counter) -> () ctx sync final { ok fault }
contract script.Counter.step(Ctx, script.Counter, int) -> (int) delta 1 { ok fault stop }
contract script.Counter.tick(Ctx, script.Counter) -> () ctx run final { ok fault stop }
contract script.Counter._ready(Ctx, script.Counter) -> () delta 1 { ok fault stop }
contract script.Counter.extends._ready(Ctx, script.Counter) -> () ctx sync final { ok fault }

script.Counter.var.count(ctx: Ctx, self: script.Counter) -> (int) {
    0
}

script.Counter.class.new(ctx: Ctx, self: script.Counter) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.Counter.count](self, op[direct script.Counter.var.count](ctx, self) @L0_0_1) @L0_0_1,
            values()
        )
    }
}

script.Counter.step(ctx: Ctx, self: script.Counter, n_0: int) -> (int) {
    let (i_0) = 0 in
    let (acc_0) = 0 in
    let (acc_4) = join {
        head(i_1: int, acc_1: int) = case scope c_0 {
            op[ltInt](i_1, n_0) @L0_15_18
        } {
            false() -> values(acc_1)
            true() -> let (acc_3) = join {
                next(acc_2: int) = values(acc_2)
            } in
            case scope c_1 {
                op[eqInt](op[modInt](i_1, 3) @L0_22_25, 0) @L0_22_27
            } {
                false() -> jump next(scope s_1 {
                    op[subInt](acc_1, 1) @L0_41_44
                })
                true() -> jump next(scope s_0 {
                    op[addInt](acc_1, op[divInt](i_1, 2) @L0_32_35) @L0_30_35
                })
            } in
            jump head(scope s_2 {
                op[addInt](i_1, 1) @L0_46_49
            }, acc_3)
        }
    } in
    jump head(i_0, acc_0) in
    seq(
        scope s_3 {
            op[swapIn member.script.Counter.count](self, op[addInt](op[load member.script.Counter.count](self) @L0_51_52, acc_4) @L0_51_54) @L0_51_54
        },
        return(scope s_4 {
            op[load member.script.Counter.count](self) @L0_56_57
        })
    )
}

script.Counter.tick(ctx: Ctx, self: script.Counter) -> () {
    seq(
        scope s_0 {
            await(op[ask task.wait_signal.SceneTree.process_frame](op[view Object](op[ask engine.call.Node.get_tree](op[view Node](self) @L0_3_6) @L0_3_6) @L0_3_8) @L0_3_8) @L0_2_8
        },
        scope s_1 {
            seq(
                case op[load rt.binding_live.script.Counter](self) @L0_9_13 {
                    false() -> fail @L0_9_13 (op[ask rt.fail.BindingTerminated](L0_9_13) @L0_9_13)
                    true() -> op[direct script.Counter.step](ctx, self, 10) @L0_9_13
                },
                values()
            )
        }
    )
}

script.Counter._ready(ctx: Ctx, self: script.Counter) -> () {
    scope s_0 {
        op[ask task.detach](op[view Task](op[ask task.start.script.Counter.tick](ctx, self) @L0_2_5) @L0_2_9, self) @L0_2_9
    }
}

script.Counter.extends._ready(ctx: Ctx, self: script.Counter) -> () {
    op[direct script.Counter._ready](ctx, self) @ℓ
}
