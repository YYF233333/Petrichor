type Task[R] = class
type Object = class
type script.Player = class extends Object bound
type script.Enemy = class extends Object bound
decl script.Player abstract at "player-1"
decl script.Enemy abstract at "enemy-1"
contract script.Player.func.strike(Ctx, int) -> (int) ctx sync delta 1 { ok fault }
contract script.Player.func.armor(Ctx, int) -> (int) ctx sync delta 1 { ok fault }
contract script.Enemy.func.answer(Ctx, int) -> (int) ctx sync delta 1 { ok fault }

script.Player.func.strike(Ctx, int) -> (int) {
start(ctx: Ctx, n: int):
    call script.Enemy.func.answer(ctx, n) @strike#func_1 {
        ok(r) -> done(r)
        fault(e_1) -> failed(e_1)
    }
done(left: int):
    end ok(left)
failed(e: Fault):
    end fault(e)
}

script.Player.func.armor(Ctx, int) -> (int) {
start(ctx: Ctx, n: int):
    half: int = pure divInt(n, 2)
    end ok(half)
}

script.Enemy.func.answer(Ctx, int) -> (int) {
start(ctx: Ctx, n: int):
    call script.Player.func.armor(ctx, n) @answer#func_2 {
        ok(r) -> done(r)
        fault(e_1) -> failed(e_1)
    }
done(half: int):
    more: int = pure addInt(half, 1)
    end ok(more)
failed(e: Fault):
    end fault(e)
}
