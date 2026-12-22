adapt(ArgsG, int) -> (R) {
start(g: ArgsG, k: int):
    case g {
        A0() -> first(k)
        A1(i) -> second(i, k)
    }
first(k: int):
    u: ArgsF = pure A1(k)
    jump send(u)
second(i: int, k: int):
    b: float = pure widen64(k)
    u: ArgsF = pure A2(i, b)
    jump send(u)
send(u: ArgsF):
    call show(u) @ℓ {
        ok(y) -> done(y)
    }
done(y: R):
    end ok(y)
}

show(ArgsF) -> (R) {
start(u: ArgsF):
    case u {
        A0() -> omitted(0)
        A1(a) -> omitted(a)
        A2(a, b) -> body(a, b)
    }
omitted(a: int):
    jump body(a, 0x3fe0000000000000)
body(a: int, b: float):
    d: bool = pure eqFloat(b, 0x3fe0000000000000)
    case d {
        true() -> first(a)
        false() -> second(b)
    }
first(a: int):
    r: R = pure Ok(a)
    end ok(r)
second(b: float):
    r: R = pure Err(b)
    end ok(r)
}
