type Task[R] = class
type Object = class
type script.A = class extends Object bound
storage rt.binding_live.script.A(script.A): bool ro shared empty BindingTerminated
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
contract script.A.self.plus(Ctx, script.A, int) -> (int) slot delta 1 pre @rt.binding_live.script.A(#1) else BindingTerminated { ok fault stop }
contract script.A.func.plus(Ctx, script.A, { A0(), A1(int) }) -> (int) delta 1 { ok fault stop }
impl script.A: script.A.self.plus = script.A.func.plus

script.A.func.plus(Ctx, script.A, { A0(), A1(int) }) -> (int) {
start(ctx: Ctx, self: script.A, args: { A0(), A1(int) }):
    end ok(1)
}
