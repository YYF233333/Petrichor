unit "res://base.pet" at "7f" [script.Base, script.Base.self.miss]
type Task[R] = class
type Object = class
type script.Base = class extends Object bound
type script.Child = class extends script.Base bound
storage rt.binding_live.script.Base(script.Base): bool ro shared empty BindingTerminated
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request value.drop[Object](Object) take [0] releases { done() }
request value.drop[script.Base](script.Base) take [0] releases { done() }
contract script.Base.self.hit(Ctx, Unowned[script.Base], int) -> (int) slot delta 1 pre @rt.binding_live.script.Base(#1) else BindingTerminated { ok fault stop }
contract script.Child.func.hit(Ctx, Unowned[script.Child], int) -> (int) delta 1 { ok fault stop }
contract array.first[T](Ctx, Type[T], &Array[T]) -> (T) { ok fault }
inst array.first[int](Ctx, Type[int], &Array[int]) -> (int)
impl script.Child: script.Base.self.hit = script.Child.func.hit

script.Child.func.hit(Ctx, Unowned[script.Child], int) -> (int) {
start(ctx: Ctx, self: Unowned[script.Child], n: int):
    end ok(n)
}
