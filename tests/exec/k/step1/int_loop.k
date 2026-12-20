request failDiv(Site) fails IntDivByZero { failed(Fault) fault }
contract run(Ctx, int) -> (int) ctx sync final { ok fault }
block run loop uses [n]
block run body uses [n, i, total]
block run div uses [n, i, total, sq]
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
    nonzero: bool = pure divisorOk(7)
    case nonzero {
        true() -> div()
        false() -> zero()
    }
div():
    r: int = pure modInt(sq, 7)
    total2: int = pure addInt(total, r)
    i2: int = pure addInt(i, 1)
    jump loop(i2, total2)
zero():
    ask failDiv(L4_18_23) @L4_18_23 {
        failed(e) -> failed(e)
    }
failed(f: Fault):
    end fault(f)
done():
    end ok(total)
}
