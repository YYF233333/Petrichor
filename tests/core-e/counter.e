type Object = class
type Node = class extends Object
type SceneTree = class extends Object
type script.Counter = class extends Node
type Task[R] = class
storage member.script.Counter.count(script.Counter): int shared pre @rt.binding_live(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live(script.Counter): bool ro shared
storage rt.object_alive(Object): bool ro shared
storage rt.depth(): int ro
storage rt.task_plan(Task): Reason ro shared
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request rt.fail.SignalSourceGone(Site) fails SignalSourceGone { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request task.release(Task) take [0] yields releases { done() }
request engine.call.Node.get_tree(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(SceneTree) null(Fault) fault }
request task.wait_signal.SceneTree.process_frame(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request task.start.script.Counter.tick(Ctx, script.Counter) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.detach(Task, script.Counter) borrow [0, 1] { done() failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Counter.init.count(Ctx, script.Counter) -> (int) delta 1 { ok fault stop }
contract script.Counter.create(Ctx, script.Counter) -> () ctx sync final { ok fault }
contract script.Counter.step(Ctx, script.Counter, int) -> (int) delta 1 { ok fault stop }
contract script.Counter.tick(Ctx, script.Counter) -> () ctx run final { ok fault stop }
contract script.Counter._ready(Ctx, script.Counter) -> () delta 1 { ok fault stop }
contract script.Counter.host._ready(Ctx, script.Counter) -> () ctx sync final { ok fault }

script.Counter.init.count(ctx: Ctx, self: script.Counter) -> (int) {
    0
}

script.Counter.create(ctx: Ctx, self: script.Counter) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.Counter.count](self, op[direct script.Counter.init.count](ctx, self) @L1_4_5) @L1_0_5,
            values()
        )
    }
}

script.Counter.step(ctx: Ctx, self: script.Counter, n: int) -> (int) {
    let (i_0) = 0 in
    let (acc_0) = 0 in
    let (acc_4) = join {
        head(i_1: int, acc_1: int) = case scope c_0 {
            op[ltInt](i_1, n) @L0_12_15
        } {
            false() -> values(acc_1)
            true() -> scope b_0 {
                let (acc_3) = join {
                    next(acc_2: int) = values(acc_2)
                } in
                case scope c_1 {
                    op[eqInt](op[modInt](i_1, 3) @L0_19_22, 0) @L0_19_24
                } {
                    false() -> jump next(scope s_1 {
                        op[subInt](acc_1, 1) @L0_33_36
                    })
                    true() -> jump next(scope s_0 {
                        op[addInt](acc_1, op[divInt](i_1, 2) @L0_27_30) @L0_25_30
                    })
                } in
                jump head(scope s_2 {
                    op[addInt](i_1, 1) @L0_37_40
                }, acc_3)
            }
        }
    } in
    jump head(i_0, acc_0) in
    seq(
        scope s_3 {
            let (c_0) = op[load member.script.Counter.count](self) @L0_41_42 in
            op[swapIn member.script.Counter.count](self, op[addInt](c_0, acc_4) @L0_41_44) @L0_41_44
        },
        return(scope s_4 {
            op[load member.script.Counter.count](self) @L0_46_47
        })
    )
}

script.Counter.tick(ctx: Ctx, self: script.Counter) -> () {
    seq(
        scope s_0 {
            await(op[ask task.wait_signal.SceneTree.process_frame](op[view Object](op[ask engine.call.Node.get_tree](op[view Node](self) @L0_1_4) @L0_1_4) @L0_0_7) @L0_0_7) @L0_0_7
        },
        scope s_1 {
            seq(
                op[direct script.Counter.step](ctx, self, 10) @L0_8_12,
                values()
            )
        }
    )
}

script.Counter._ready(ctx: Ctx, self: script.Counter) -> () {
    scope s_0 {
        op[ask task.detach](op[view Task](op[ask task.start.script.Counter.tick](ctx, self) @L0_0_3) @L0_0_3, self) @L0_0_7
    }
}

script.Counter.host._ready(ctx: Ctx, self: script.Counter) -> () {
    op[direct script.Counter._ready](ctx, self) @L0_0_1
}
