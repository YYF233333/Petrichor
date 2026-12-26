type Task = class
storage rt.task_plan(Task): Reason ro shared
contract running(Ctx) -> (bool) { ok }
contract helper(Ctx) -> (int) { ok stop }
contract plain(Ctx) -> (int) { ok stop }
contract body(Ctx) -> (int) ctx run final { ok stop }
contract host(Ctx) -> (int) ctx sync final { ok }
block helper inside uses [c] facts [isRun(c)]
block helper halted uses [c] facts [isRun(c)]
block plain halted uses [c] facts [isRun(c)]

running(Ctx) -> (bool) {
start(c: Ctx):
    active: bool = check isRun(c)
    end ok(active)
}

helper(Ctx) -> (int) {
start(c: Ctx):
    case c {
        sync(i) -> outside()
        run(t) -> inside(t)
    }
outside():
    end ok(5)
inside(t1: &Task):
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

plain(Ctx) -> (int) {
start(c: Ctx):
    call helper(c) @plain#func_1 {
        ok(n) -> done(n)
        stop(r) -> halted(r)
    }
done(n1: int):
    end ok(n1)
halted(r1: Reason):
    end stop(r1)
}

body(Ctx) -> (int) {
start(c: Ctx):
    call plain(c) @body#func_1 {
        ok(n) -> done(n)
        stop(r) -> halted(r)
    }
done(n1: int):
    end ok(n1)
halted(r1: Reason):
    end stop(r1)
}

host(Ctx) -> (int) {
start(c: Ctx):
    call helper(c) @host#func_1 {
        ok(n) -> done(n)
    }
done(n1: int):
    end ok(n1)
}
