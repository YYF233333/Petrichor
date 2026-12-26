type Task[R] = class
type Object = class
type script.A = class extends Object bound
storage rt.binding_live.script.A(script.A): bool ro shared empty BindingTerminated
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request trouble() { failed(Fault) fault }
contract script.A.self.make(Ctx, script.A) -> () ctx sync slot delta 0 pre @rt.binding_live.script.A(#1) else BindingTerminated { ok fault }
contract script.A.as.make(Ctx, script.A) -> () ctx sync delta 0 { ok fault }
contract script.A.func.make(Ctx) -> () ctx sync delta 1 { ok fault }
contract script.A.func.use(Ctx, script.A) -> () ctx sync delta 1 { ok fault }
contract script.A.func.above(Ctx, script.A) -> () ctx sync delta 1 { ok fault }
contract script.A.func.here(Ctx, script.A) -> () ctx sync delta 1 { ok fault }
impl script.A: script.A.self.make = script.A.as.make
block script.A.func.use there uses [ctx, self] facts [@rt.binding_live.script.A(self)]

script.A.func.make(Ctx) -> () {
start(ctx: Ctx):
    ask trouble() @ℓ {
        failed(e_1) -> failed(e_1)
    }
failed(e: Fault):
    end fault(e)
}

script.A.as.make(Ctx, script.A) -> () {
start(ctx: Ctx, self: script.A):
    call script.A.func.make(ctx) @ℓ {
        ok() -> done()
        fault(e_1) -> failed(e_1)
    }
done():
    end ok()
failed(e: Fault):
    end fault(e)
}

script.A.func.use(Ctx, script.A) -> () {
start(ctx: Ctx, self: script.A):
    live: bool = check @rt.binding_live.script.A(self)
    case live {
        false() -> gone()
        true() -> there()
    }
gone():
    ask rt.fail.BindingTerminated(use#func_7) @use#func_7 {
        failed(e_1) -> failed(e_1)
    }
there():
    call dispatch script.A.self.make(ctx, self) @use#func_7 {
        ok() -> done()
        fault(e_2) -> failed(e_2)
    }
done():
    end ok()
failed(e: Fault):
    end fault(e)
}

script.A.func.above(Ctx, script.A) -> () {
start(ctx: Ctx, self: script.A):
    call script.A.func.use(ctx, self) @above#func_3 {
        ok() -> done()
        fault(e_1) -> failed(e_1)
    }
done():
    end ok()
failed(e: Fault):
    end fault(e)
}

script.A.func.here(Ctx, script.A) -> () {
start(ctx: Ctx, self: script.A):
    ask trouble() @here#func_5 {
        failed(e_1) -> failed(e_1)
    }
failed(e: Fault):
    end fault(e)
}
