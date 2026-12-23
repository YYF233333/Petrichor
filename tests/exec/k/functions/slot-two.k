type Object = class
type script.A = class extends Object bound
type script.B = class extends script.A bound
contract script.A.self.plus(Ctx, script.A, int) -> (int) slot delta 1 { ok fault stop }
contract script.A.func.plus(Ctx, script.A, int) -> (int) delta 1 { ok fault stop }
contract call(Ctx, script.A, int) -> (int) delta 1 { ok fault stop }
impl script.A: script.A.self.plus = script.A.func.plus
impl script.B: script.A.self.plus = script.A.func.plus

script.A.func.plus(Ctx, script.A, int) -> (int) {
start(ctx: Ctx, self: script.A, n: int):
    sum: int = pure addInt(n, 100)
    end ok(sum)
}

call(Ctx, script.A, int) -> (int) {
start(ctx: Ctx, self: script.A, n: int):
    call dispatch script.A.self.plus(ctx, self, n) @call#func_1 {
        ok(r_) -> next(r_)
        fault(e_) -> failed(e_)
        stop(why_) -> stopped(why_)
    }
next(r: int):
    end ok(r)
failed(e: Fault):
    end fault(e)
stopped(why: Reason):
    end stop(why)
}
