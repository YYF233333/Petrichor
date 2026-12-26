type Task[R] = class
contract g(Ctx) -> (int) { ok stop }
contract f(Ctx) -> (int) { ok stop }

g(Ctx) -> (int) {
start(c: Ctx):
    call f(c) @g#func_1 {
        ok(n) -> done(n)
    }
done(n1: int):
    end ok(n1)
}

f(Ctx) -> (int) {
start(c: Ctx):
    end ok(1)
}
