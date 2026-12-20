storage rt.depth(): int ro
request rt.fail(Site) { failed(Fault) fault }
contract main(Ctx, int) -> (int) ctx sync final { ok fault }
contract rec(Ctx, int) -> (int) delta 1 { ok fault }
block main check uses [c, n]
block main go uses [c, n]
block rec step uses [c, n]
block rec check uses [c, m]
block rec go uses [c, m]

main(Ctx, int) -> (int) {
start(c: Ctx, n: int):
    d: Empty+int = load rt.depth()
    case d {
        Empty() -> deep()
        Full(v) -> check(v)
    }
check(v1: int):
    room: bool = pure depthOk(v1)
    case room {
        true() -> go()
        false() -> deep()
    }
go():
    call rec(c, n) @L2_5_11 {
        ok(r) -> done(r)
        fault(e) -> failed(e)
    }
done(r1: int):
    end ok(r1)
deep():
    ask rt.fail[CallDepth](L2_5_11) @L2_5_11 {
        failed(e2) -> failed(e2)
    }
failed(f: Fault):
    end fault(f)
}

rec(Ctx, int) -> (int) {
start(c: Ctx, n: int):
    last: bool = pure leInt(n, 0)
    case last {
        true() -> bottom()
        false() -> step()
    }
bottom():
    d: Empty+int = load rt.depth()
    case d {
        Empty() -> fin(0)
        Full(v) -> fin(v)
    }
fin(r: int):
    end ok(r)
step():
    m: int = pure subInt(n, 1)
    d2: Empty+int = load rt.depth()
    case d2 {
        Empty() -> deep()
        Full(v2) -> check(v2)
    }
check(v3: int):
    room: bool = pure depthOk(v3)
    case room {
        true() -> go()
        false() -> deep()
    }
go():
    call rec(c, m) @L5_12_20 {
        ok(r2) -> fin(r2)
        fault(e) -> failed(e)
    }
deep():
    ask rt.fail[CallDepth](L5_12_20) @L5_12_20 {
        failed(e2) -> failed(e2)
    }
failed(f: Fault):
    end fault(f)
}
