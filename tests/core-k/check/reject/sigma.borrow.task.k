type Node = class
type Task = class
storage rt.task_plan(Task): Reason ro shared
request release(Node) take [0] releases { reply() }
request use(Node) borrow [0] { done() }
request wait() yields { waiting(Ticket[()]) }
contract body(Ctx, &Node) -> () ctx run final { ok stop }
block body slept uses [x]
block body on uses [x]

body(Ctx, &Node) -> () {
start(c: Ctx, x: &Node):
    ask wait() @body#func_1 {
        waiting(t) -> slept(t)
    }
slept(u: Ticket[()]):
    park u {
        resume(z) -> on(),
        stop(r) -> halt(r)
    }
on():
    ask use(x) @body#func_2 {
        done() -> out()
    }
out():
    end ok()
halt(w: Reason):
    end stop(w)
}
