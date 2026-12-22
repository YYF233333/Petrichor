type Object = class
type script.Pose = (at: Vector2, tags: Array[String], scale: float)
prim Vector2.new(float, float) -> Vector2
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
request value.copy[script.Pose](script.Pose) borrow [0] yields { done(script.Pose) failed(Fault) fault }
request value.drop[script.Pose](script.Pose) take [0] yields releases { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Pose.default.tags(Ctx) -> (Array[String]) delta 1 { ok fault stop }
contract script.Pose.default.scale(Ctx) -> (float) delta 1 { ok fault stop }
contract script.A.grow(Ctx, script.Pose) -> (script.Pose) delta 1 { ok fault stop }
contract script.A.demo(Ctx) -> (float) delta 1 { ok fault stop }
impl script.Pose: default.tags = script.Pose.default.tags
impl script.Pose: default.scale = script.Pose.default.scale

script.Pose.default.tags(ctx: Ctx) -> (Array[String]) {
    op[ask array.new[String]](op[type String]() @L3_28_30) @L3_28_30
}

script.Pose.default.scale(ctx: Ctx) -> (float) {
    2.0
}

script.A.grow(ctx: Ctx, p: script.Pose) -> (script.Pose) {
    let (q_0) = scope s_0 {
        op[ask value.copy[script.Pose]](p) @L6_13_14
    } in
    let (q_1) = replace(q_0, scope s_1 {
        let (at_0) = op[field at](q_0) @L7_4_8 in
        op[make script.Pose](op[Vector2.with_x](at_0, op[addFloat](op[Vector2.x](at_0) @L7_4_10, 1.5) @L7_4_17) @L7_4_17, op[ask value.copy[Array[String]]](op[field tags](q_0) @L7_4_17) @L7_4_17, op[field scale](q_0) @L7_4_17) @L7_4_17
    }) in
    seq(
        scope s_2 {
            op[ask array.push[String]](op[field tags](q_1) @L8_4_10, op[ask value.copy[String]]("big") @L8_18_23) @L8_4_24
        },
        return(q_1)
    )
}

script.A.demo(ctx: Ctx) -> (float) {
    let (p_0) = scope s_0 {
        let (at_0) = op[Vector2.new](op[floatOfInt](1) @L11_30_31, op[floatOfInt](2) @L11_33_34) @L11_22_35 in
        op[make script.Pose](at_0, op[direct script.Pose.default.tags](ctx) @L11_12_36, op[direct script.Pose.default.scale](ctx) @L11_12_36) @L11_12_36
    } in
    return(scope s_1 {
        op[Vector2.x](op[field at](op[direct script.A.grow](ctx, op[ask value.copy[script.Pose]](p_0) @L12_16_17) @L12_11_18) @L12_11_21) @L12_11_23
    })
}
