type Task[R] = class
type Object = class
type script.A = class extends Object bound
decl script.A concrete at "0"
storage rt.binding_live.script.A(script.A): bool ro shared empty BindingTerminated
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
contract script.A.self.plus(Ctx, script.A, int) -> (int) slot delta 1 pre @rt.binding_live.script.A(#1) else BindingTerminated { ok fault stop }
contract script.A.class.attach(Ctx, script.A) -> () ctx sync final { ok }
impl script.A: class.attach = script.A.class.attach

script.A.class.attach(Ctx, script.A) -> () {
start(ctx: Ctx, self: script.A):
    end ok()
}
