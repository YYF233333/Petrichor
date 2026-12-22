unit "library" at "0" [Answer]
type Object = class
type RefCounted = class extends Object
type Task[R] = class
type script.Clock = class extends RefCounted bound
type Answer[A] = { ok(A), fault(Fault) }
storage member.script.Clock.ticks(script.Clock): int shared pre @rt.binding_live.script.Clock(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Clock(script.Clock): bool ro shared empty BindingTerminated
storage rt.task_plan(Task): Reason ro shared
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request object.hold[script.Clock](Unowned[script.Clock]) yields { done(script.Clock) failed(Fault) fault }
request rt.release(RefCounted) take [0] yields releases { done() }
request signal.of.script.Clock.signal.done(Unowned[script.Clock]) { done(Signal[()]) }
request signal.wait[()](Signal[()]) borrow [0] yields { waiting(Ticket[Answer[()]]) failed(Fault) fault }
request value.drop[Signal[()]](Signal[()]) take [0] releases { done() }
contract script.Clock.func.run(Ctx, Unowned[script.Clock]) -> (script.Clock) ctx run final { ok fault stop }

script.Clock.func.run(ctx: Ctx, self: Unowned[script.Clock]) -> (script.Clock) {
    seq(
        scope s_0 {
            case await(op[ask signal.wait[()]](op[ask signal.of.script.Clock.signal.done](self) @run#func_3) @run#func_2) @run#func_2 {
                ok(u_0) -> values()
                fault(f_0) -> fail @run#func_2 (f_0)
            }
        },
        seq(
            scope s_1 {
                seq(
                    op[swapIn member.script.Clock.ticks](self, op[addInt](op[load member.script.Clock.ticks](self) @run#func_5, 1) @run#func_4) @run#func_4,
                    values()
                )
            },
            return(scope s_2 {
                op[ask object.hold[script.Clock]](self) @run#func_8
            })
        )
    )
}
