type Object = class
storage rt.task_plan(Task): Reason ro
request task.wait_signal(Object) yields { waiting(Ticket[()]) failed(Fault) fault }
request engine.call(Object, int, bool) yields { ok() }
contract checked(Ctx, Object) -> (int) ctx run final { ok fault stop }
contract plain(Ctx) -> (int) ctx sync final { ok stop }
contract helper(Ctx) -> (int) { ok stop }
block checked woke uses [c, source]
block checked told uses [c]

checked(Ctx, Object) -> (int) {
start(c: Ctx, source: Object):
    ask task.wait_signal[Object, ping](source) @L3_5_20 {
        waiting(t) -> sleep(t)
        failed(e) -> failed(e)
    }
sleep(t1: Ticket[()]):
    park t1 {
        resume(v) -> woke(),
        stop(r) -> halted(r)
    }
woke():
    ask engine.call[Object, notification, h4023243586](source, 77, false) @L4_5_40 {
        ok() -> told()
    }
told():
    call helper(c) @L5_5_12 {
        ok(n) -> done(n)
        stop(r2) -> halted(r2)
    }
done(n1: int):
    end ok(n1)
halted(r1: Reason):
    end stop(r1)
failed(f: Fault):
    end fault(f)
}

plain(Ctx) -> (int) {
start(c: Ctx):
    call helper(c) @L8_5_12 {
        ok(n) -> done(n)
        stop(r) -> halted(r)
    }
done(n1: int):
    end ok(n1)
halted(r1: Reason):
    end stop(r1)
}

helper(Ctx) -> (int) {
start(c: Ctx):
    case c {
        sync(i) -> outside()
        run(t) -> inside(t)
    }
outside():
    end ok(5)
inside(t1: Task):
    plan: Empty+Reason = load rt.task_plan(t1)
    case plan {
        Empty() -> going()
        Full(r) -> halted(r)
    }
going():
    end ok(6)
halted(r1: Reason):
    end stop(r1)
}
