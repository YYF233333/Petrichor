unit "engine" at "4.8" [Object, Node]
unit "res://parent.pet" at "0" [script.Parent, script.Parent.func.hurt, script.Parent.self.hurt, member.script.Parent.hp, rt.binding_live.script.Parent]
type Task[R] = class
type Object = class
type Node = class extends Object
type script.Parent = class extends Node bound
type script.Child = class extends script.Parent bound
type script.Child.Shield = class extends Object bound
storage member.script.Parent.hp(script.Parent): int shared pre @rt.binding_live.script.Parent(#0) else BindingTerminated empty SlotEmpty
storage member.script.Child.Shield.left(script.Child.Shield): int shared pre @rt.binding_live.script.Child.Shield(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Parent(script.Parent): bool ro shared empty BindingTerminated
storage rt.binding_live.script.Child.Shield(script.Child.Shield): bool ro shared empty BindingTerminated
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Parent.func.hurt(Ctx, script.Parent, int) -> (int) delta 1 { ok fault stop }
contract script.Parent.self.hurt(Ctx, script.Parent, int) -> (int) slot delta 1 pre @rt.binding_live.script.Parent(#1) else BindingTerminated { ok fault stop }
contract script.Child.func.hurt(Ctx, script.Child, int) -> (int) delta 1 { ok fault stop }
contract script.Child.func.twice(Ctx, script.Child, int) -> (int) delta 1 { ok fault stop }
contract script.Child.Shield.func.absorb(Ctx, script.Child.Shield, int) -> (int) delta 1 { ok fault stop }
impl script.Child: script.Parent.self.hurt = script.Child.func.hurt

script.Child.func.hurt(ctx: Ctx, self: script.Child, n: int) -> (int) {
    return(scope s_0 {
        op[direct script.Parent.func.hurt](ctx, op[view script.Parent](self) @hurt#func_5, op[divInt](n, 2) @hurt#func_6_0) @hurt#func_5
    })
}

script.Child.func.twice(ctx: Ctx, self: script.Child, n: int) -> (int) {
    seq(
        scope s_0 {
            seq(
                op[dispatch script.Parent.self.hurt](ctx, op[view script.Parent](self) @twice#func_4, n) @twice#func_4,
                values()
            )
        },
        return(scope s_1 {
            op[load member.script.Parent.hp](op[view script.Parent](self) @twice#func_7) @twice#func_7
        })
    )
}

script.Child.Shield.func.absorb(ctx: Ctx, self: script.Child.Shield, n: int) -> (int) {
    return(scope s_0 {
        op[subInt](n, op[load member.script.Child.Shield.left](self) @Shield.absorb#func_4) @Shield.absorb#func_2_0
    })
}
