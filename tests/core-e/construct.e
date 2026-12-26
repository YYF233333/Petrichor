type Task[R] = class
type Object = class
type RefCounted = class extends Object
type script.A.Item = class extends RefCounted bound
type script.A.Probe = class extends RefCounted bound
storage member.script.A.Probe.size(script.A.Probe): int shared pre @rt.binding_live.script.A.Probe(#0) else BindingTerminated empty SlotEmpty
storage member.script.A.Probe.target(script.A.Probe): script.A.Item shared pre @rt.binding_live.script.A.Probe(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.A.Probe(script.A.Probe): bool ro shared empty BindingTerminated
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request rt.ensure_class[script.A.Probe](Ctx, Type[script.A.Probe]) yields { ready() failed(Fault) fault }
request object.new[script.A.Probe](Type[script.A.Probe]) yields { made(script.A.Probe) failed(Fault) fault }
request object.deliver[script.A.Probe](script.A.Probe) take [0] yields { done(script.A.Probe) failed(Fault) fault }
request rt.release(RefCounted) take [0] yields releases { done() }
request test.pick() { done(script.A.Item) }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.A.Probe.class.var(Ctx, Unowned[script.A.Probe]) -> () delta 0 { ok fault stop }
contract script.A.Probe.func._init(Ctx, Unowned[script.A.Probe], int) -> () delta 1 { ok fault stop }
contract script.A.Probe.class.new(Ctx, int) -> (script.A.Probe) delta 0 { ok fault stop }
contract script.A.func.demo(Ctx) -> (int) delta 1 { ok fault stop }

script.A.Probe.class.var(ctx: Ctx, self: Unowned[script.A.Probe]) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.A.Probe.size](self, 1) @size#init_0,
            values()
        )
    }
}

script.A.Probe.func._init(ctx: Ctx, self: Unowned[script.A.Probe], n: int) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.A.Probe.size](self, n) @Probe._init#func_1,
            values()
        )
    }
}

script.A.Probe.class.new(ctx: Ctx, n: int) -> (script.A.Probe) {
    seq(
        op[ask rt.ensure_class[script.A.Probe]](ctx, op[type script.A.Probe]() @ℓ) @ℓ,
        let (made_0) = op[ask object.new[script.A.Probe]](op[type script.A.Probe]() @ℓ) @ℓ in
        let (self_0) = op[view Unowned[script.A.Probe]](made_0) @ℓ in
        seq(
            op[direct script.A.Probe.class.var](ctx, self_0) @ℓ,
            seq(
                op[direct script.A.Probe.func._init](ctx, self_0, n) @ℓ,
                made_0
            )
        )
    )
}

script.A.func.demo(ctx: Ctx) -> (int) {
    return(scope s_0 {
        let (n_0) = 3 in
        let (target_0) = op[ask test.pick]() @demo#func_10 in
        let (probe_0) = op[direct script.A.Probe.class.new](ctx, n_0) @demo#func_5 in
        seq(
            op[swapIn member.script.A.Probe.target](probe_0, target_0) @demo#func_7,
            let (probe_1) = op[ask object.deliver[script.A.Probe]](probe_0) @demo#func_5 in
            op[load member.script.A.Probe.size](probe_1) @demo#func_11
        )
    })
}
