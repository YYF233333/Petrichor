type Task[R] = class
contract task(Ctx) -> () { ok }
contract host(Ctx, Ctx) -> () ctx sync final { ok }

task(ctx: Ctx) -> () {
    values()
}

host(ctx: Ctx, other: Ctx) -> () {
    op[direct task](other) @host#func_1
}
