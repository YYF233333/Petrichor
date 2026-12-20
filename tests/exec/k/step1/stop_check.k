type Object = class
type Resource = class extends Object
type script.Checker = class extends Object
type Task = class
storage rt.task_plan(Task): Reason ro
request task.wait_signal.Resource.changed(Resource) borrow [0] yields { waiting(Ticket[()]) failed(Fault) fault }
request engine.call.Object.notification(Object, int, bool) borrow [0] yields { ok() }
request task.start.script.Checker.checked(Ctx, script.Checker, Resource) borrow [1, 2] yields { started(Task) failed(Fault) fault }
request task.detach(Task, script.Checker) borrow [0, 1] { done() failed(Fault) fault }
request task.release(Task) take [0] releases { done() }
contract script.Checker.checked(Ctx, script.Checker, Resource) -> (int) ctx run final { ok fault stop }
contract script.Checker.host.plain(Ctx, script.Checker) -> (int) ctx sync final { ok stop }
contract script.Checker.host.start(Ctx, script.Checker, Resource) -> () ctx sync final { ok fault }
contract script.Checker.helper(Ctx) -> (int) { ok stop }
block script.Checker.checked sleep uses [c, source]
block script.Checker.checked woke uses [c, source]
block script.Checker.checked told uses [c]
block script.Checker.host.start started uses [self]
block script.Checker.host.start done uses [t1]
block script.Checker.host.start undone uses [t1]

script.Checker.checked(Ctx, script.Checker, Resource) -> (int) {
start(c: Ctx, self: script.Checker, source: Resource):
    ask task.wait_signal.Resource.changed(source) @L3_5_20 {
        waiting(t) -> sleep(t)
        failed(e) -> failed(e)
    }
sleep(t1: Ticket[()]):
    park t1 {
        resume(v) -> woke(),
        stop(r) -> halted(r)
    }
woke():
    o: Object = pure view(source)
    ask engine.call.Object.notification(o, 77, false) @L4_5_40 {
        ok() -> told()
    }
told():
    call script.Checker.helper(c) @L5_5_12 {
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

script.Checker.host.plain(Ctx, script.Checker) -> (int) {
start(c: Ctx, self: script.Checker):
    call script.Checker.helper(c) @L8_5_12 {
        ok(n) -> done(n)
        stop(r) -> halted(r)
    }
done(n1: int):
    end ok(n1)
halted(r1: Reason):
    end stop(r1)
}

script.Checker.host.start(Ctx, script.Checker, Resource) -> () {
start(c: Ctx, self: script.Checker, source: Resource):
    ask task.start.script.Checker.checked(c, self, source) @L9_5_20 {
        started(t) -> started(t)
        failed(e) -> failed(e)
    }
started(t1: Task):
    ask task.detach(t1, self) @L9_5_29 {
        done() -> done()
        failed(e2) -> undone(e2)
    }
done():
    ask task.release(t1) @L9_5_20 {
        done() -> ok()
    }
ok():
    end ok()
undone(f2: Fault):
    ask task.release(t1) @L9_5_20 {
        done() -> failed(f2)
    }
failed(f: Fault):
    end fault(f)
}

script.Checker.helper(Ctx) -> (int) {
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
