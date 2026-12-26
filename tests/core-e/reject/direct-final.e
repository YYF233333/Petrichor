type Task[R] = class
contract body(Ctx) -> () ctx run final { ok }
contract start(Ctx) -> () { ok }

body(ctx: Ctx) -> () {
    values()
}

start(ctx: Ctx) -> () {
    op[direct body](ctx) @start#func_1
}
