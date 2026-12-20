request halt() { done() quit(Reason) stop }
contract helper(Ctx) -> () { ok stop }
contract host(Ctx) -> () ctx sync final { ok }

helper(ctx: Ctx) -> () {
    op[ask halt]() @L1_1_2
}

host(ctx: Ctx) -> () {
    op[direct helper](ctx) @L2_1_2
}
