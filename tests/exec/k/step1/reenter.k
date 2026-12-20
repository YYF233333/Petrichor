type Object = class
storage rt.depth(): int ro
request failDepth(Site) fails CallDepth { failed(Fault) fault }
request engine.call(Object, int, bool) yields { ok() }
contract _notification(Ctx, Object, int) -> () ctx sync final { ok fault }
contract dive(Ctx, Object, int) -> () delta 1 { ok fault }
block _notification check uses [c, self, what]
block _notification go uses [c, self, what]

_notification(Ctx, Object, int) -> () {
start(c: Ctx, self: Object, what: int):
    deeper: bool = pure ltInt(100000, what)
    case deeper {
        true() -> check()
        false() -> out()
    }
out():
    end ok()
check():
    d: Empty+int = load rt.depth()
    case d {
        Empty() -> limit()
        Full(v) -> test(v)
    }
test(v1: int):
    room: bool = pure depthOk(v1)
    case room {
        true() -> go()
        false() -> limit()
    }
go():
    call dive(c, self, what) @L4_9_25 {
        ok() -> out()
        fault(e) -> failed(e)
    }
limit():
    ask failDepth(L4_9_25) @L4_9_25 {
        failed(e2) -> failed(e2)
    }
failed(f: Fault):
    end fault(f)
}

dive(Ctx, Object, int) -> () {
start(c: Ctx, self: Object, what: int):
    next: int = pure subInt(what, 1)
    ask engine.call[Object, notification, h4023243586](self, next, false) @L5_9_30 {
        ok() -> done()
    }
done():
    end ok()
}
