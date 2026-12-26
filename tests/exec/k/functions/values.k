type Task[R] = class
type Object = class
type RefCounted = class extends Object
type script.A = class extends Object bound
type script.B = class extends script.A bound
storage rt.binding_live.script.A(script.A): bool ro shared empty BindingTerminated
storage rt.callable[func(int) -> int](func(int) -> int): bool ro shared
request func.new.add(RefCounted, int, RefCounted) take [0, 2] enters add { made(func(int) -> int) }
request func.static.twice() enters twice { made(func(int) -> int) }
request func.method.script.A.self.plus(script.A) borrow [0] enters script.A.self.plus { made(func(int) -> int) }
request value.drop[func(int) -> int](func(int) -> int) take [0] releases { done() }
request value.copy[func(int) -> int](func(int) -> int) borrow [0] { done(func(int) -> int) }
contract add(Ctx, &RefCounted, int, &RefCounted, int) -> (int) delta 1 { ok fault stop }
contract twice(Ctx, int) -> (int) delta 1 { ok fault stop }
contract script.A.self.plus(Ctx, script.A, int) -> (int) slot delta 1 pre @rt.binding_live.script.A(#1) else BindingTerminated { ok fault stop }
contract script.A.func.plus(Ctx, script.A, int) -> (int) delta 1 { ok fault stop }
contract script.B.func.plus(Ctx, script.B, int) -> (int) delta 1 { ok fault stop }
contract call(Ctx, func(int) -> int, int) -> (int) delta 1 { ok fault stop }
contract closure(Ctx, RefCounted, int, RefCounted, int) -> (func(int) -> int, int) delta 1 { ok fault stop }
contract static() -> (func(int) -> int) { ok }
contract method(script.A) -> (func(int) -> int) { ok }
impl script.A: script.A.self.plus = script.A.func.plus
impl script.B: script.A.self.plus = script.B.func.plus

add(Ctx, &RefCounted, int, &RefCounted, int) -> (int) {
start(ctx: Ctx, first: &RefCounted, base: int, second: &RefCounted, n: int):
    sum: int = pure addInt(base, n)
    end ok(sum)
}

twice(Ctx, int) -> (int) {
start(ctx: Ctx, n: int):
    sum: int = pure addInt(n, n)
    end ok(sum)
}

script.A.func.plus(Ctx, script.A, int) -> (int) {
start(ctx: Ctx, self: script.A, n: int):
    sum: int = pure addInt(n, 100)
    end ok(sum)
}

script.B.func.plus(Ctx, script.B, int) -> (int) {
start(ctx: Ctx, self: script.B, n: int):
    sum: int = pure addInt(n, 200)
    end ok(sum)
}

call(Ctx, func(int) -> int, int) -> (int) {
start(ctx: Ctx, f: func(int) -> int, n: int):
    live: bool = check @rt.callable[func(int) -> int](f)
    case live {
        false() -> ended()
        true() -> go()
    }
ended():
    end ok(-1)
go():
    call f(ctx, n) @call#func_1 {
        ok(r_) -> next(r_)
        fault(e_) -> failed(e_)
        stop(why_) -> stopped(why_)
    }
next(r: int):
    twice: int = pure addInt(r, 1000)
    end ok(twice)
failed(e: Fault):
    end fault(e)
stopped(why: Reason):
    end stop(why)
}

closure(Ctx, RefCounted, int, RefCounted, int) -> (func(int) -> int, int) {
start(ctx: Ctx, a: RefCounted, base: int, b: RefCounted, n: int):
    ask func.new.add(a, base, b) @closure#func_1 {
        made(f_) -> made(f_)
    }
made(f: func(int) -> int):
    call f(ctx, n) @closure#func_2 {
        ok(r_) -> next(r_)
        fault(e_) -> failed(e_)
        stop(why_) -> stopped(why_)
    }
next(r: int):
    end ok(f, r)
failed(e: Fault):
    end fault(e)
stopped(why: Reason):
    end stop(why)
}

static() -> (func(int) -> int) {
start():
    ask func.static.twice() @static#func_1 {
        made(f_) -> done(f_)
    }
done(f: func(int) -> int):
    end ok(f)
}

method(script.A) -> (func(int) -> int) {
start(self: script.A):
    ask func.method.script.A.self.plus(self) @method#func_1 {
        made(f_) -> done(f_)
    }
done(f: func(int) -> int):
    end ok(f)
}
