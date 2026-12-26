type Task[R] = class
type Object = class
type RefCounted = class extends Object
type script.A.Item = class extends RefCounted bound
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request value.copy[String](String) borrow [0] { done(String) }
request value.copy[script.A.Item](script.A.Item) borrow [0] { done(script.A.Item) failed(Fault) fault }
request value.drop[String](String) take [0] releases { done() }
request value.drop[script.A.Item](script.A.Item) take [0] yields releases { done() }
request text.concat(String, String) borrow [0, 1] { done(String) }
request rt.print(String) borrow [0] yields { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract value.text[X](Ctx, Type[X], &X) -> (String) delta 0 { ok fault stop }
contract script.A.Item.class.new(Ctx, String) -> (script.A.Item) delta 0 { ok fault stop }
contract script.A.func.take(Ctx, script.A.Item) -> (int) delta 1 { ok fault stop }
contract script.A.func.demo(Ctx) -> () delta 1 { ok fault stop }
inst value.text[int](Ctx, Type[int], &int) -> (String)

script.A.func.take(ctx: Ctx, item: script.A.Item) -> (int) {
    return(1)
}

script.A.func.demo(ctx: Ctx) -> () {
    scope s_0 {
        let (t_0) = op[direct script.A.Item.class.new](ctx, op[ask value.copy[String]]("a") @demo#func_13) @demo#func_12 in
        let (t_1) = op[direct script.A.func.take](ctx, op[ask value.copy[script.A.Item]](t_0) @demo#func_9) @demo#func_8 in
        op[ask rt.print](op[ask text.concat]("got ", op[direct value.text[int]](ctx, op[type int]() @demo#func_4, t_1) @demo#func_4) @demo#func_4) @demo#func_4
    }
}
