type Task = class
storage rt.depth(): int ro
storage rt.callable[func(int) -> int](func(int) -> int): bool ro shared
storage rt.call_depth[func(int) -> int](func(int) -> int): int ro shared
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request func.new.apply(func(int) -> int) take [0] enters apply { made(func(int) -> int) }
call direct pre depthOk(@rt.depth()) else CallDepth
contract apply(Ctx, &func(int) -> int, int) -> (int) delta 1 { ok fault stop }
block apply s_chk uses [ctx, f, x]
block apply s_live uses [ctx, f, x] facts [@rt.callable[func(int) -> int](f)]
block apply s_invoke uses [ctx, f, x] facts [@rt.callable[func(int) -> int](f), depthOk(@rt.call_depth[func(int) -> int](f))]
block apply r_chk uses [ctx, f, x] facts [isRun(ctx)]
block apply r_live uses [ctx, f, x] facts [isRun(ctx), @rt.callable[func(int) -> int](f)]
block apply r_invoke uses [ctx, f, x] facts [isRun(ctx), @rt.callable[func(int) -> int](f), depthOk(@rt.call_depth[func(int) -> int](f))]
block apply halted uses [ctx] facts [isRun(ctx)]

apply(Ctx, &func(int) -> int, int) -> (int) {
start(ctx: Ctx, f: &func(int) -> int, x: int):
    case ctx {
        sync(i) -> s_chk()
        run(t) -> r_chk(t)
    }
s_chk():
    s_valid: bool = check @rt.callable[func(int) -> int](f)
    case s_valid {
        false() -> dead()
        true() -> s_live()
    }
s_live():
    s_below: bool = check depthOk(@rt.call_depth[func(int) -> int](f))
    case s_below {
        false() -> deep()
        true() -> s_invoke()
    }
s_invoke():
    call f(ctx, x) @apply#func_1 {
        ok(sy) -> done(sy)
        fault(sc) -> bad(sc)
    }
r_chk(t1: &Task):
    r_valid: bool = check @rt.callable[func(int) -> int](f)
    case r_valid {
        false() -> dead()
        true() -> r_live()
    }
r_live():
    r_below: bool = check depthOk(@rt.call_depth[func(int) -> int](f))
    case r_below {
        false() -> deep()
        true() -> r_invoke()
    }
r_invoke():
    call f(ctx, x) @apply#func_1 {
        ok(ry) -> done(ry)
        fault(rc) -> bad(rc)
        stop(rr) -> halted(rr)
    }
dead():
    ask rt.fail.BindingTerminated(apply#func_1) @apply#func_1 {
        failed(a) -> bad(a)
    }
deep():
    ask rt.fail.CallDepth(apply#func_1) @apply#func_1 {
        failed(b) -> bad(b)
    }
done(n: int):
    end ok(n)
bad(reason: Fault):
    end fault(reason)
halted(why: Reason):
    end stop(why)
}
