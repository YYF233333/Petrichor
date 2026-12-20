contract task(Ctx) -> () { ok }
contract host(Ctx, Ctx) -> () ctx sync final { ok }

task(ctx: Ctx) -> () {
    values()
}

host(ctx: Ctx, other: Ctx) -> () {
    op[direct task](other) @L1_1_2
}
