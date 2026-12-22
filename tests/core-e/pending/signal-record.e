unit "library" at "0" [Answer]
type Object = class
type Node = class extends Object
type Task[R] = class
type script.A = class extends Node bound
type Answer[A] = { ok(A), fault(Fault) }
storage rt.binding_live.script.A(script.A): bool ro shared empty BindingTerminated
storage rt.task_plan(Task): Reason ro shared
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request signal.of.script.A.moved(script.A) { done(Signal[(x: int, y: int)]) }
request signal.wait[(x: int, y: int)](Signal[(x: int, y: int)]) borrow [0] yields { waiting(Ticket[Answer[(x: int, y: int)]]) failed(Fault) fault }
request value.drop[Signal[(x: int, y: int)]](Signal[(x: int, y: int)]) take [0] releases { done() }
contract script.A.watch(Ctx, script.A) -> (int) ctx run final { ok fault stop }

script.A.watch(ctx: Ctx, self: script.A) -> (int) {
    let (e_0) = scope s_0 {
        case await(op[ask signal.wait[(x: int, y: int)]](op[ask signal.of.script.A.moved](self) @L3_19_24) @L3_13_24) @L3_13_24 {
            ok(e_1) -> e_1
            fault(f_0) -> fail @L3_13_24 (f_0)
        }
    } in
    return(scope s_1 {
        op[subInt](op[field x](e_0) @L4_11_14, op[field y](e_0) @L4_17_20) @L4_11_20
    })
}
