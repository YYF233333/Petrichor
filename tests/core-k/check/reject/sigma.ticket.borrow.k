type Task[R] = class
type Node = class
request release(Node) take [0] releases { reply() }
request use(Node) borrow [0] { done() }
request ask_node() { waiting(Ticket[&Node]) }
contract get(Ctx) -> (int) ctx run final { ok stop }

get(Ctx) -> (int) {
start(ctx: Ctx):
    ask ask_node() @get#func_1 {
        waiting(t) -> wait(t)
    }
wait(q: Ticket[&Node]):
    park q {
        resume(n) -> got(n),
        stop(r) -> halt(r)
    }
got(x: &Node):
    ask use(x) @get#func_3 {
        done() -> out()
    }
halt(r1: Reason):
    end stop(r1)
out():
    end ok(1)
}
