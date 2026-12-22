unit "res://shared.pet" at "0" [script.Shared.Damageable, script.Shared.Damageable.self.hit, rt.binding_live.script.Shared.Damageable]
type Object = class
type Node = class extends Object
type script.Shared.Damageable = interface
type script.A.Enemy = class extends Node bound implements [script.Shared.Damageable]
storage member.script.A.Enemy.hp(script.A.Enemy): int shared pre @rt.binding_live.script.A.Enemy(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Shared.Damageable(script.Shared.Damageable): bool ro shared empty BindingTerminated
storage rt.binding_live.script.A.Enemy(script.A.Enemy): bool ro shared empty BindingTerminated
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request value.drop[script.Shared.Damageable](script.Shared.Damageable) take [0] yields releases { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Shared.Damageable.self.hit(Ctx, Unowned[script.Shared.Damageable], { A0(), A1(int) }) -> (int) slot delta 1 pre @rt.binding_live.script.Shared.Damageable(#1) else BindingTerminated { ok fault stop }
contract script.A.Enemy.func.hit(Ctx, script.A.Enemy, { A0(), A1(int), A2(int, bool) }) -> (int) delta 1 { ok fault stop }
contract script.A.func.strike(Ctx, script.Shared.Damageable) -> (int) delta 1 { ok fault stop }
impl script.A.Enemy: script.Shared.Damageable.self.hit = script.A.Enemy.func.hit

script.A.Enemy.func.hit(ctx: Ctx, self: script.A.Enemy, args: { A0(), A1(int), A2(int, bool) }) -> (int) {
    let (amount_0, crit_0) = case args {
        A0() -> values(1, false)
        A1(a_0) -> values(a_0, false)
        A2(a_1, c_0) -> values(a_1, c_0)
    } in
    seq(
        scope s_0 {
            let (r_0) = op[mulInt](amount_0, case crit_0 {
                true() -> 2
                false() -> 1
            }) @Enemy.hit#func_3_0 in
            op[swapIn member.script.A.Enemy.hp](self, op[subInt](op[load member.script.A.Enemy.hp](self) @Enemy.hit#func_2, r_0) @Enemy.hit#func_1) @Enemy.hit#func_1
        },
        return(scope s_1 {
            op[load member.script.A.Enemy.hp](self) @Enemy.hit#func_11
        })
    )
}

script.A.func.strike(ctx: Ctx, d: script.Shared.Damageable) -> (int) {
    return(scope s_0 {
        op[addInt](op[dispatch script.Shared.Damageable.self.hit](ctx, op[view Unowned[script.Shared.Damageable]](d) @strike#func_4, op[make { A0(), A1(int) } A0]() @strike#func_6) @strike#func_6, op[dispatch script.Shared.Damageable.self.hit](ctx, op[view Unowned[script.Shared.Damageable]](d) @strike#func_8, op[make { A0(), A1(int) } A1](3) @strike#func_10) @strike#func_10) @strike#func_2_0
    })
}
