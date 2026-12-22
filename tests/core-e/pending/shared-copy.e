unit "res://path.pet" at "0" [Path, slot.Path.points.get, slot.Path.points.set, rt.binding_live.Path, rt.shares.Path.points]
type Object = class
type Path = interface
prim Vector2.new.float.float(float, float) -> Vector2
storage rt.binding_live.Path(Path): bool ro shared empty BindingTerminated
storage rt.shares.Path.points(Path): bool ro shared empty BindingTerminated
storage static.script.A.made(): int shared empty SlotEmpty
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request packed.push[PackedVector2Array](PackedVector2Array, Vector2) borrow [0] { done(bool) }
request value.drop[PackedVector2Array](PackedVector2Array) take [0] releases { done() }
request value.drop[Path](Path) take [0] yields releases { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract slot.Path.points.get(Ctx, Unowned[Path]) -> (PackedVector2Array) slot delta 1 pre @rt.binding_live.Path(#1) else BindingTerminated { ok fault stop }
contract slot.Path.points.set(Ctx, Unowned[Path], PackedVector2Array) -> () slot delta 1 pre @rt.binding_live.Path(#1) else BindingTerminated { ok fault stop }
contract script.A.next(Ctx) -> (Vector2) delta 1 { ok fault stop }
contract script.A.add(Ctx, Path) -> () delta 1 { ok fault stop }

script.A.next(ctx: Ctx) -> (Vector2) {
    seq(
        op[swapIn static.script.A.made](op[addInt](op[load static.script.A.made]() @next#func_2, 1) @next#func_1) @next#func_1,
        op[Vector2.new.float.float](0x4014000000000000, 0x4018000000000000) @next#func_7
    )
}

script.A.add(ctx: Ctx, x: Path) -> () {
    scope s_0 {
        let (have_0) = case op[load rt.shares.Path.points](x) @add#func_4 {
            true() -> op[Full[PackedVector2Array]](op[dispatch slot.Path.points.get](ctx, op[view Unowned[Path]](x) @add#func_3) @add#func_4) @add#func_4
            false() -> op[Empty[PackedVector2Array]]() @add#func_4
        } in
        let (v_0) = op[direct script.A.next](ctx) @add#func_9 in
        case have_0 {
            Full(pts_0) -> seq(
                op[ask packed.push[PackedVector2Array]](pts_0, v_0) @add#func_6,
                values()
            )
            Empty() -> let (pts_1) = op[dispatch slot.Path.points.get](ctx, op[view Unowned[Path]](x) @add#func_3) @add#func_4 in
            seq(
                op[ask packed.push[PackedVector2Array]](pts_1, v_0) @add#func_6,
                op[dispatch slot.Path.points.set](ctx, op[view Unowned[Path]](x) @add#func_3, pts_1) @add#func_6
            )
        }
    }
}
