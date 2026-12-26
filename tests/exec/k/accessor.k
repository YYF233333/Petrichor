type Task[R] = class
type Node = class extends Object
type Object = class
type script.Guarded = class extends Node bound
storage member.script.Guarded.hp(script.Guarded): int shared pre @rt.binding_live.script.Guarded(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Guarded(script.Guarded): bool ro shared empty BindingTerminated
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
contract script.Guarded.extends.hp.set(Ctx, script.Guarded, int) -> () ctx sync final { ok fault }
block script.Guarded.extends.hp.set bad1 uses [ctx_0, self_1, to_2]
block script.Guarded.extends.hp.set ok3 uses [ctx_0, self_1, to_2] facts [@rt.binding_live.script.Guarded(self_1)]

script.Guarded.extends.hp.set(Ctx, script.Guarded, int) -> () {
start0(ctx_0: Ctx, self_1: script.Guarded, to_2: int):
    ok_6: bool = check @rt.binding_live.script.Guarded(self_1)
    case ok_6 {
        false() -> bad1()
        true() -> ok3()
    }
bad1():
    ask rt.fail.BindingTerminated(hp#func_1) @hp#func_1 {
        failed(y_4) -> failed2(y_4)
    }
failed2(z_5: Fault):
    end fault(z_5)
ok3():
    old_3: Empty+int = swap member.script.Guarded.hp(self_1, Full(1))
    end ok()
}
