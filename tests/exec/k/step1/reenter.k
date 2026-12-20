type Object = class
type script.Reenter = class extends Object
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request engine.call.Object.notification(Object, int, bool) borrow [0] yields { ok() }
contract script.Reenter.host._notification(Ctx, script.Reenter, int) -> () ctx sync final { ok fault }
contract script.Reenter.dive(Ctx, script.Reenter, int) -> () delta 1 { ok fault }
block script.Reenter.host._notification check uses [c, self, what]
block script.Reenter.host._notification test uses [c, self, what]
block script.Reenter.host._notification go uses [c, self, what]

script.Reenter.host._notification(Ctx, script.Reenter, int) -> () {
start(c: Ctx, self: script.Reenter, what: int):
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
    call script.Reenter.dive(c, self, what) @L4_9_25 {
        ok() -> out()
        fault(e) -> failed(e)
    }
limit():
    ask rt.fail.CallDepth(L4_9_25) @L4_9_25 {
        failed(e2) -> failed(e2)
    }
failed(f: Fault):
    end fault(f)
}

script.Reenter.dive(Ctx, script.Reenter, int) -> () {
start(c: Ctx, self: script.Reenter, what: int):
    next: int = pure subInt(what, 1)
    o: Object = pure view(self)
    ask engine.call.Object.notification(o, next, false) @L5_9_30 {
        ok() -> done()
    }
done():
    end ok()
}
