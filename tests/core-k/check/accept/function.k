type Task[R] = class
storage rt.depth(): int ro
storage rt.callable[func(int) -> int](func(int) -> int): bool ro shared
storage rt.call_depth[func(int) -> int](func(int) -> int): int ro shared
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request func.new.apply(func(int) -> int) take [0] enters apply { made(func(int) -> int) }
call direct pre depthOk(@rt.depth()) else CallDepth
contract apply(Ctx, &func(int) -> int, int) -> (int) ctx sync delta 1 { ok fault }
block apply live uses [ctx, f, x] facts [@rt.callable[func(int) -> int](f)]
block apply invoke uses [ctx, f, x] facts [@rt.callable[func(int) -> int](f), depthOk(@rt.call_depth[func(int) -> int](f))]

apply(Ctx, &func(int) -> int, int) -> (int) {
start(ctx: Ctx, f: &func(int) -> int, x: int):
    valid: bool = check @rt.callable[func(int) -> int](f)
    case valid {
        false() -> dead()
        true() -> live()
    }
live():
    below: bool = check depthOk(@rt.call_depth[func(int) -> int](f))
    case below {
        false() -> deep()
        true() -> invoke()
    }
dead():
    ask rt.fail.BindingTerminated(apply#func_1) @apply#func_1 {
        failed(a) -> bad(a)
    }
deep():
    ask rt.fail.CallDepth(apply#func_1) @apply#func_1 {
        failed(b) -> bad(b)
    }
invoke():
    call f(ctx, x) @apply#func_1 {
        ok(y) -> done(y)
        fault(c) -> bad(c)
    }
done(n: int):
    end ok(n)
bad(reason: Fault):
    end fault(reason)
}
