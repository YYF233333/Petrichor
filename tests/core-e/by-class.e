type Task[R] = class
type Object = class
type RefCounted = class extends Object
type Node = class extends Object
type script.Hit = interface
type script.Base = class extends Node bound implements [script.Hit]
type script.Sub = class extends script.Base bound
type script.Low = class extends script.Sub bound
type script.Kept = class extends RefCounted bound implements [script.Hit]
storage rt.binding_live.script.Base(script.Base): bool ro shared empty BindingTerminated
storage rt.binding_live.script.Hit(script.Hit): bool ro shared empty BindingTerminated
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request value.drop[script.Hit](script.Hit) take [0] yields releases { done() }
request test.note(int) yields { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Base.self.hurt(Ctx, script.Base, int) -> (int) ctx sync slot delta 1 pre @rt.binding_live.script.Base(#1) else BindingTerminated { ok fault }
contract script.Hit.self.hurt(Ctx, Unowned[script.Hit], int) -> (int) ctx sync slot delta 1 pre @rt.binding_live.script.Hit(#1) else BindingTerminated { ok fault }
contract script.Base.func.hurt(Ctx, script.Base, int) -> (int) ctx sync delta 1 { ok fault }
contract script.Base.func.twice(Ctx, script.Base, int) -> (int) ctx sync delta 1 { ok fault }
contract script.Sub.func.hurt(Ctx, script.Sub, int) -> (int) ctx sync delta 1 { ok fault }
contract script.Kept.func.hurt(Ctx, Unowned[script.Kept], int) -> (int) ctx sync delta 1 { ok fault }
contract script.A.func.strike(Ctx, script.Hit, int) -> (int) ctx sync delta 1 { ok fault }
contract script.A.func.again(Ctx, script.Hit, int) -> (int) ctx sync delta 1 { ok fault }
impl script.Base: script.Base.self.hurt = script.Base.func.hurt
impl script.Base: script.Hit.self.hurt = script.Base.func.hurt
impl script.Sub: script.Base.self.hurt = script.Sub.func.hurt
impl script.Sub: script.Hit.self.hurt = script.Sub.func.hurt
impl script.Kept: script.Hit.self.hurt = script.Kept.func.hurt

script.Base.func.hurt(ctx: Ctx, self: script.Base, n: int) -> (int) {
    return(n)
}

script.Base.func.twice(ctx: Ctx, self: script.Base, n: int) -> (int) {
    let (a) = op[dispatch script.Base.self.hurt](ctx, self, n) @ℓ in
    return(op[addInt](a, op[dispatch script.Base.self.hurt](ctx, self, 1) @ℓ) @ℓ)
}

script.Sub.func.hurt(ctx: Ctx, self: script.Sub, n: int) -> (int) {
    return(op[mulInt](op[direct script.Base.func.hurt](ctx, op[view script.Base](self) @ℓ, n) @ℓ, 10) @ℓ)
}

script.Kept.func.hurt(ctx: Ctx, self: Unowned[script.Kept], n: int) -> (int) {
    seq(
        op[ask test.note](n) @ℓ,
        return(op[negInt](n) @ℓ)
    )
}

script.A.func.strike(ctx: Ctx, d: script.Hit, n: int) -> (int) {
    return(op[dispatch script.Hit.self.hurt](ctx, op[view Unowned[script.Hit]](d) @ℓ, n) @ℓ)
}

script.A.func.again(ctx: Ctx, d: script.Hit, n: int) -> (int) {
    let (a) = op[dispatch script.Hit.self.hurt](ctx, op[view Unowned[script.Hit]](d) @ℓ, n) @ℓ in
    return(op[addInt](a, op[dispatch script.Hit.self.hurt](ctx, op[view Unowned[script.Hit]](d) @ℓ, 1) @ℓ) @ℓ)
}
