type Task[R] = class
type script.Rec = class bound
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
contract script.Rec.host.main(Ctx, script.Rec, int) -> (int) ctx sync final { ok fault }
contract script.Rec.rec(Ctx, int) -> (int) delta 1 { ok fault }
block script.Rec.host.main check uses [c, n]
block script.Rec.host.main go uses [c, n]
block script.Rec.rec step uses [c, n]
block script.Rec.rec check uses [c, m]
block script.Rec.rec go uses [c, m]

script.Rec.host.main(Ctx, script.Rec, int) -> (int) {
start(c: Ctx, self: script.Rec, n: int):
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
    call script.Rec.rec(c, n) @host.main#func_1 {
        ok(r) -> done(r)
        fault(e) -> failed(e)
    }
done(r1: int):
    end ok(r1)
deep():
    ask rt.fail.CallDepth(host.main#func_1) @host.main#func_1 {
        failed(e2) -> failed(e2)
    }
failed(f: Fault):
    end fault(f)
}

script.Rec.rec(Ctx, int) -> (int) {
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
    call script.Rec.rec(c, m) @rec#func_1 {
        ok(r2) -> fin(r2)
        fault(e) -> failed(e)
    }
deep():
    ask rt.fail.CallDepth(rec#func_1) @rec#func_1 {
        failed(e2) -> failed(e2)
    }
failed(f: Fault):
    end fault(f)
}
