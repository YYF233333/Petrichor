contract run(Ctx, int) -> (int) ctx sync final { ok }
block run loop uses [n]
block run body uses [n, i, total]
block run done uses [total]

run(Ctx, int) -> (int) {
start(c: Ctx, n: int):
    jump loop(0, 0)
loop(i: int, total: int):
    more: bool = pure ltInt(i, n)
    case more {
        true() -> body()
        false() -> done()
    }
body():
    sq: int = pure mulInt(i, i)
    r: int = pure modInt(sq, 7)
    total2: int = pure addInt(total, r)
    i2: int = pure addInt(i, 1)
    jump loop(i2, total2)
done():
    end ok(total)
}
