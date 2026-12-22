unit "library" at "0" [Answer]
type Object = class
type Node = class extends Object
type Task[R] = class
type script.A.Enemy = class extends Node bound
type Answer[A] = { ok(A), fault(Fault) }
storage rt.task_plan(Task): Reason ro shared
request task.start.script.A.spawn(Ctx, script.A.Enemy) yields enters script.A.spawn { started(Task[script.A.Enemy]) failed(Fault) fault }
request task.wait[script.A.Enemy](Task[script.A.Enemy]) borrow [0] yields { waiting(Ticket[Answer[script.A.Enemy]]) failed(Fault) fault }
request task.wait[Node](Task[Node]) borrow [0] yields { waiting(Ticket[Answer[Node]]) failed(Fault) fault }
request value.copy[Task[Node]](Task[Node]) borrow [0] { done(Task[Node]) }
request task.release(Task) take [0] yields releases { done() }
contract script.A.spawn(Ctx, script.A.Enemy) -> (script.A.Enemy) ctx run final { ok fault stop }
contract script.A.first(Ctx, script.A.Enemy) -> (Node) ctx run final { ok fault stop }

script.A.spawn(ctx: Ctx, e: script.A.Enemy) -> (script.A.Enemy) {
    return(e)
}

script.A.first(ctx: Ctx, e: script.A.Enemy) -> (Node) {
    let (t_0) = scope s_0 {
        op[ask task.start.script.A.spawn](ctx, e) @L6_10_18
    } in
    let (any_0) = scope s_1 {
        op[ask value.copy[Task[Node]]](op[view Task[Node]](op[borrow](t_0) @L7_23_24) @L7_23_24) @L7_23_24
    } in
    seq(
        scope s_2 {
            case await(op[ask task.wait[script.A.Enemy]](t_0) @L8_1_8) @L8_1_8 {
                ok(e_1) -> values()
                fault(f_0) -> fail @L8_1_8 (f_0)
            }
        },
        return(scope s_3 {
            case await(op[ask task.wait[Node]](any_0) @L9_8_17) @L9_8_17 {
                ok(n_0) -> n_0
                fault(f_1) -> fail @L9_8_17 (f_1)
            }
        })
    )
}
