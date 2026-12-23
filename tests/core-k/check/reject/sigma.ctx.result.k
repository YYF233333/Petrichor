type Task = class
request detach(Task) borrow [0] { done() }
contract mine(Ctx) -> (Ctx) { ok }
contract get(Ctx) -> (int) { ok }

mine(Ctx) -> (Ctx) {
start(ctx: Ctx):
    end ok(ctx)
}

get(Ctx) -> (int) {
start(ctx: Ctx):
    call mine(ctx) @get#func_1 {
        ok(c0) -> got(c0)
    }
got(c: Ctx):
    case c {
        sync(i) -> out()
        run(t) -> out()
    }
out():
    end ok(1)
}
