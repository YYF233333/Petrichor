type Task[R] = class
type Object = class
type RefCounted = class extends Object
type script.A = class extends Object bound
storage rt.binding_live.script.A(script.A): bool ro shared empty BindingTerminated
contract script.A.self.take(Ctx, script.A, RefCounted, &RefCounted, int, RefCounted) -> () slot delta 1 pre @rt.binding_live.script.A(#1) else BindingTerminated { ok fault stop }
contract script.A.func.take(Ctx, script.A, RefCounted, &RefCounted, int, RefCounted) -> () delta 1 { ok fault stop }
contract give(Ctx, script.A, RefCounted, &RefCounted, int, RefCounted) -> () delta 1 { ok fault stop }
impl script.A: script.A.self.take = script.A.func.take

script.A.func.take(Ctx, script.A, RefCounted, &RefCounted, int, RefCounted) -> () {
start(ctx: Ctx, self: script.A, first: RefCounted, lent: &RefCounted, n: int, last: RefCounted):
    end ok()
}

give(Ctx, script.A, RefCounted, &RefCounted, int, RefCounted) -> () {
start(ctx: Ctx, to: script.A, first: RefCounted, lent: &RefCounted, n: int, last: RefCounted):
    call dispatch script.A.self.take(ctx, to, first, lent, n, last) @give#func_1 {
        ok() -> done()
        fault(e_) -> failed(e_)
        stop(why_) -> stopped(why_)
    }
done():
    end ok()
failed(e: Fault):
    end fault(e)
stopped(why: Reason):
    end stop(why)
}
