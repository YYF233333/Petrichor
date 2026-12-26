type Task[R] = class
request wait(int) yields { waiting(Ticket[int]) }
contract inner(Ctx, int) -> (int) ctx run { ok stop }
contract body(Ctx, int) -> (int) ctx run final { ok stop }
block inner sleep uses [k]
block inner woke uses [k]
block body done uses [k]

inner(Ctx, int) -> (int) {
start(c: Ctx, k: int):
    ask wait(k) @inner#func_1 {
        waiting(t0) -> sleep(t0)
    }
sleep(t: Ticket[int]):
    park t {
        resume(v) -> woke(v),
        stop(why) -> halted(why)
    }
woke(w: int):
    s: int = pure addInt(w, k)
    end ok(s)
halted(r: Reason):
    end stop(r)
}

body(Ctx, int) -> (int) {
start(c: Ctx, k: int):
    call inner(c, k) @body#func_1 {
        ok(n) -> done(n)
        stop(r) -> halted(r)
    }
done(n1: int):
    m: int = pure mulInt(n1, k)
    end ok(m)
halted(r1: Reason):
    end stop(r1)
}
