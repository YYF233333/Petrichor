type Task[R] = class
contract task(Ctx) -> () ctx run { ok }
contract host(Ctx) -> () ctx sync final { ok }

task(ctx: Ctx) -> () {
    values()
}

host(ctx: Ctx) -> () {
    op[direct task](ctx) @host#func_1
}
