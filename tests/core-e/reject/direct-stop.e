type Task[R] = class
request halt() { done() quit(Reason) stop }
contract helper(Ctx) -> () { ok stop }
contract host(Ctx) -> () ctx sync final { ok }

helper(ctx: Ctx) -> () {
    op[ask halt]() @helper#func_1
}

host(ctx: Ctx) -> () {
    op[direct helper](ctx) @host#func_1
}
