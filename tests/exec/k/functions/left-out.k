type Task[R] = class
contract call(Ctx, func(int, int =) -> int, int) -> (int) { ok fault stop }

call(Ctx, func(int, int =) -> int, int) -> (int) {
start(ctx: Ctx, f: func(int, int =) -> int, n: int):
    call f(ctx, n) @call#func_1 {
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
