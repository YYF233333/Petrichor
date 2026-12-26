type Task[R] = class
type Object = class
type RefCounted = class extends Object
type Node = class extends Object
type Points = class extends RefCounted
type script.Path = interface
type script.Plain = class extends Node bound implements [script.Path]
type script.Line = class extends Node bound implements [script.Path]
storage member.script.Plain.points(script.Plain): Points shared pre @rt.binding_live.script.Plain(#0) else BindingTerminated empty SlotEmpty
storage static.script.A.made(): int shared empty SlotEmpty
storage rt.binding_live.script.Path(script.Path): bool ro shared empty BindingTerminated
storage rt.binding_live.script.Plain(script.Plain): bool ro shared empty BindingTerminated
storage rt.shares.script.Path.self.points.get(script.Path): bool ro shared empty BindingTerminated
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request test.push(Points, int) borrow [0] { done(bool) }
request test.line_points(script.Line) yields { done(Points) }
request test.set_line_points(script.Line, Points) borrow [1] yields { done() }
request value.copy[Points](Points) borrow [0] { done(Points) }
request value.drop[Points](Points) take [0] releases { done() }
request value.drop[script.Path](script.Path) take [0] yields releases { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Path.self.points.get(Ctx, Unowned[script.Path]) -> (Points) ctx sync slot delta 1 pre @rt.binding_live.script.Path(#1) else BindingTerminated { ok fault }
contract script.Path.self.points.set(Ctx, Unowned[script.Path], Points) -> () ctx sync slot delta 1 pre @rt.binding_live.script.Path(#1) else BindingTerminated { ok fault }
contract script.Plain.var.points.get(Ctx, script.Plain) -> (Points) ctx sync delta 1 { ok fault }
contract script.Plain.var.points.set(Ctx, script.Plain, Points) -> () ctx sync delta 1 { ok fault }
contract script.Line.var.points.get(Ctx, script.Line) -> (Points) ctx sync delta 1 { ok fault }
contract script.Line.var.points.set(Ctx, script.Line, Points) -> () ctx sync delta 1 { ok fault }
contract script.A.func.next(Ctx) -> (int) ctx sync delta 1 { ok fault }
contract script.A.func.add(Ctx, script.Path) -> () ctx sync delta 1 { ok fault }
impl script.Plain: script.Path.self.points.get = script.Plain.var.points.get
impl script.Plain: script.Path.self.points.set = script.Plain.var.points.set
impl script.Line: script.Path.self.points.get = script.Line.var.points.get
impl script.Line: script.Path.self.points.set = script.Line.var.points.set

script.Plain.var.points.get(ctx: Ctx, self: script.Plain) -> (Points) {
    return(op[ask value.copy[Points]](op[load member.script.Plain.points](self) @ℓ) @ℓ)
}

script.Plain.var.points.set(ctx: Ctx, self: script.Plain, new: Points) -> () {
    scope s_0 {
        seq(
            op[swapIn member.script.Plain.points](self, new) @ℓ,
            values()
        )
    }
}

script.Line.var.points.get(ctx: Ctx, self: script.Line) -> (Points) {
    return(op[ask test.line_points](self) @ℓ)
}

script.Line.var.points.set(ctx: Ctx, self: script.Line, new: Points) -> () {
    scope s_0 {
        seq(
            op[ask test.set_line_points](self, new) @ℓ,
            values()
        )
    }
}

script.A.func.next(ctx: Ctx) -> (int) {
    seq(
        op[swapIn static.script.A.made](op[addInt](op[load static.script.A.made]() @ℓ, 1) @ℓ) @ℓ,
        op[load static.script.A.made]() @ℓ
    )
}

script.A.func.add(ctx: Ctx, x: script.Path) -> () {
    scope s_0 {
        let (have_0) = case op[load rt.shares.script.Path.self.points.get](x) @ℓ {
            true() -> op[Full[Points]](op[dispatch script.Path.self.points.get](ctx, op[view Unowned[script.Path]](x) @ℓ) @ℓ) @ℓ
            false() -> op[Empty[Points]]() @ℓ
        } in
        let (n_0) = op[direct script.A.func.next](ctx) @ℓ in
        case op[borrow](have_0) @ℓ {
            Full(pts_0) -> seq(
                op[ask test.push](pts_0, n_0) @ℓ,
                values()
            )
            Empty() -> let (pts_1) = op[dispatch script.Path.self.points.get](ctx, op[view Unowned[script.Path]](x) @ℓ) @ℓ in
            seq(
                op[ask test.push](pts_1, n_0) @ℓ,
                op[dispatch script.Path.self.points.set](ctx, op[view Unowned[script.Path]](x) @ℓ, pts_1) @ℓ
            )
        }
    }
}
