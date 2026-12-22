unit "res://damageable.pet" at "0" [Damageable, slot.Damageable.hit, rt.binding_live.Damageable]
type Object = class
type Node = class extends Object
type Damageable = interface
type script.A.Enemy = class extends Node bound implements [Damageable]
storage member.script.A.Enemy.hp(script.A.Enemy): int shared pre @rt.binding_live.script.A.Enemy(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.Damageable(Damageable): bool ro shared empty BindingTerminated
storage rt.binding_live.script.A.Enemy(script.A.Enemy): bool ro shared empty BindingTerminated
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request value.drop[Damageable](Damageable) take [0] yields releases { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract slot.Damageable.hit(Ctx, Unowned[Damageable], { A0(), A1(int) }) -> (int) slot delta 1 pre @rt.binding_live.Damageable(#1) else BindingTerminated { ok fault stop }
contract script.A.Enemy.hit(Ctx, script.A.Enemy, { A0(), A1(int), A2(int, bool) }) -> (int) delta 1 { ok fault stop }
contract script.A.strike(Ctx, Damageable) -> (int) delta 1 { ok fault stop }
impl script.A.Enemy: slot.Damageable.hit = script.A.Enemy.hit

script.A.Enemy.hit(ctx: Ctx, self: script.A.Enemy, args: { A0(), A1(int), A2(int, bool) }) -> (int) {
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

script.A.strike(ctx: Ctx, d: Damageable) -> (int) {
    return(scope s_0 {
        op[addInt](op[dispatch slot.Damageable.hit](ctx, op[view Unowned[Damageable]](d) @strike#func_4, op[make { A0(), A1(int) } A0]() @strike#func_6) @strike#func_6, op[dispatch slot.Damageable.hit](ctx, op[view Unowned[Damageable]](d) @strike#func_8, op[make { A0(), A1(int) } A1](3) @strike#func_10) @strike#func_10) @strike#func_2_0
    })
}
