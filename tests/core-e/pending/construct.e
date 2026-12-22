type Object = class
type RefCounted = class extends Object
type script.Item = class extends RefCounted bound
type script.Probe = class extends RefCounted bound
storage member.script.Probe.size(script.Probe): int shared pre @rt.binding_live.script.Probe(#0) else BindingTerminated empty SlotEmpty
storage member.script.Probe.target(script.Probe): script.Item shared pre @rt.binding_live.script.Probe(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Probe(script.Probe): bool ro shared empty BindingTerminated
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request static.ensure[script.Probe](Ctx, Type[script.Probe]) yields { ready() failed(Fault) fault }
request object.new[script.Probe](Type[script.Probe]) yields { made(script.Probe) failed(Fault) fault }
request object.deliver[script.Probe](script.Probe) take [0] yields { done(script.Probe) failed(Fault) fault }
request rt.release(RefCounted) take [0] yields releases { done() }
request test.pick() { done(script.Item) }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Probe.fields(Ctx, Unowned[script.Probe]) -> () delta 0 { ok fault stop }
contract script.Probe._init(Ctx, Unowned[script.Probe], int) -> () delta 1 { ok fault stop }
contract script.Probe.new(Ctx, int) -> (script.Probe) delta 0 { ok fault stop }
contract script.A.demo(Ctx) -> (int) delta 1 { ok fault stop }

script.Probe.fields(ctx: Ctx, self: Unowned[script.Probe]) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.Probe.size](self, 1) @L2_4_12,
            values()
        )
    }
}

script.Probe._init(ctx: Ctx, self: Unowned[script.Probe], n: int) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.Probe.size](self, n) @L4_22_30,
            values()
        )
    }
}

script.Probe.new(ctx: Ctx, n: int) -> (script.Probe) {
    seq(
        op[ask static.ensure[script.Probe]](ctx, op[type script.Probe]() @ℓ) @ℓ,
        let (made_0) = op[ask object.new[script.Probe]](op[type script.Probe]() @ℓ) @ℓ in
        let (self_0) = op[view Unowned[script.Probe]](made_0) @ℓ in
        seq(
            op[direct script.Probe.fields](ctx, self_0) @ℓ,
            seq(
                op[direct script.Probe._init](ctx, self_0, n) @ℓ,
                made_0
            )
        )
    )
}

script.A.demo(ctx: Ctx) -> (int) {
    return(scope s_0 {
        let (n_0) = 3 in
        let (target_0) = op[ask test.pick]() @L6_36_42 in
        let (probe_0) = op[direct script.Probe.new](ctx, n_0) @L6_11_43 in
        seq(
            op[swapIn member.script.Probe.target](probe_0, target_0) @L6_24_42,
            let (probe_1) = op[ask object.deliver[script.Probe]](probe_0) @L6_11_43 in
            op[load member.script.Probe.size](probe_1) @L6_11_48
        )
    })
}
