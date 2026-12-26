type Task[R] = class
type Object = class
type script.A.Pose = (at: Vector2, tags: Array[String], scale: float)
prim Vector2.new.float.float(float, float) -> Vector2
prim Vector2.x(Vector2) -> float
prim Vector2.with_x(Vector2, float) -> Vector2
prim floatOfInt(int) -> float
prim addFloat(float, float) -> float
storage array.writable[String](Array[String]): bool ro shared
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.ReadOnly(Site) fails ReadOnly { failed(Fault) fault }
request array.new[String](Type[String]) { done(Array[String]) }
request array.push[String](Array[String], String) take [1] borrow [0] pre @array.writable[String](#0) else ReadOnly { done() }
request value.copy[String](String) borrow [0] { done(String) }
request value.copy[Array[String]](Array[String]) borrow [0] { done(Array[String]) }
request value.drop[Array[String]](Array[String]) take [0] yields releases { done() }
request value.copy[script.A.Pose](script.A.Pose) borrow [0] { done(script.A.Pose) failed(Fault) fault }
request value.drop[script.A.Pose](script.A.Pose) take [0] yields releases { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.A.Pose.var.tags(Ctx) -> (Array[String]) delta 1 { ok fault stop }
contract script.A.Pose.var.scale(Ctx) -> (float) delta 1 { ok fault stop }
contract script.A.func.grow(Ctx, script.A.Pose) -> (script.A.Pose) delta 1 { ok fault stop }
contract script.A.func.demo(Ctx) -> (float) delta 1 { ok fault stop }
impl script.A.Pose: default.tags = script.A.Pose.var.tags
impl script.A.Pose: default.scale = script.A.Pose.var.scale

script.A.Pose.var.tags(ctx: Ctx) -> (Array[String]) {
    op[ask array.new[String]](op[type String]() @Pose.tags#init_0) @Pose.tags#init_0
}

script.A.Pose.var.scale(ctx: Ctx) -> (float) {
    0x4000000000000000
}

script.A.func.grow(ctx: Ctx, p: script.A.Pose) -> (script.A.Pose) {
    let (q_0) = scope s_0 {
        op[ask value.copy[script.A.Pose]](p) @grow#func_2
    } in
    let (q_1) = replace(q_0, scope s_1 {
        let (at_0) = op[field script.A.Pose at](q_0) @grow#func_6 in
        op[make script.A.Pose](op[Vector2.with_x](at_0, op[addFloat](op[Vector2.x](at_0) @grow#func_7, 0x3ff8000000000000) @grow#func_3) @grow#func_3, op[ask value.copy[Array[String]]](op[field script.A.Pose tags](q_0) @grow#func_3) @grow#func_3, op[field script.A.Pose scale](q_0) @grow#func_3) @grow#func_3
    }) in
    seq(
        scope s_2 {
            op[ask array.push[String]](op[field script.A.Pose tags](q_1) @grow#func_12, op[ask value.copy[String]]("big") @grow#func_15) @grow#func_14
        },
        return(q_1)
    )
}

script.A.func.demo(ctx: Ctx) -> (float) {
    let (p_0) = scope s_0 {
        let (at_0) = op[Vector2.new.float.float](op[floatOfInt](1) @demo#func_9, op[floatOfInt](2) @demo#func_10) @demo#func_8 in
        op[make script.A.Pose](at_0, op[direct script.A.Pose.var.tags](ctx) @demo#func_4, op[direct script.A.Pose.var.scale](ctx) @demo#func_4) @demo#func_4
    } in
    return(scope s_1 {
        op[Vector2.x](op[field script.A.Pose at](op[direct script.A.func.grow](ctx, op[ask value.copy[script.A.Pose]](p_0) @demo#func_15) @demo#func_14) @demo#func_16) @demo#func_17
    })
}
