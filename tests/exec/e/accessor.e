type Task[R] = class
type Node = class extends Object
type Object = class
type script.Guarded = class extends Node bound
storage member.script.Guarded.hp(script.Guarded): int shared pre @rt.binding_live.script.Guarded(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Guarded(script.Guarded): bool ro shared empty BindingTerminated
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
contract script.Guarded.extends.hp.set(Ctx, script.Guarded, int) -> () ctx sync final { ok fault }

script.Guarded.extends.hp.set(ctx: Ctx, self: script.Guarded, to: int) -> () {
    seq(
        op[swapIn member.script.Guarded.hp](self, 1) @hp#func_1,
        values()
    )
}
