type Task[R] = class
storage keep(int): Ctx
contract f(Ctx) -> (Ctx) { ok }

f(Ctx) -> (Ctx) {
start(c: Ctx):
    end ok(c)
}
