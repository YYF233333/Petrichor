type Task[R] = class
type Option[T] = { None(), Some(T) }
type Object = class
type RefCounted = class extends Object
type script.A.Ammo = class extends RefCounted bound
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request value.copy[script.A.Ammo](script.A.Ammo) borrow [0] { done(script.A.Ammo) failed(Fault) fault }
request value.drop[Object](Object) take [0] yields releases { done() }
request value.drop[script.A.Ammo?](script.A.Ammo?) take [0] yields releases { done() }
request object.as[script.A.Ammo](Object) borrow [0] { done(script.A.Ammo?) }
request func.new.script.A.func.reload() enters script.A.func.reload { made(func(script.A.Ammo) -> script.A.Ammo) }
request value.drop[func(script.A.Ammo) -> Object](func(script.A.Ammo) -> Object) take [0] yields releases { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.A.func.reload(Ctx, script.A.Ammo) -> (script.A.Ammo) delta 1 { ok fault stop }
contract script.A.func.demo(Ctx, script.A.Ammo) -> (bool) delta 1 { ok fault stop }

script.A.func.reload(ctx: Ctx, a: script.A.Ammo) -> (script.A.Ammo) {
    return(a)
}

script.A.func.demo(ctx: Ctx, a: script.A.Ammo) -> (bool) {
    let (make_0) = scope s_0 {
        op[view func(script.A.Ammo) -> Object](op[ask func.new.script.A.func.reload]() @demo#func_7) @demo#func_7
    } in
    let (o_0) = scope s_1 {
        op[value](ctx, make_0, op[ask value.copy[script.A.Ammo]](a) @demo#func_13) @demo#func_12
    } in
    return(scope s_2 {
        case op[borrow](op[ask object.as[script.A.Ammo]](o_0) @demo#func_15) @demo#func_15 {
            None() -> false
            Some(a_1) -> true
        }
    })
}
