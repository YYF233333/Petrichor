home "res://player.pet" script.Player
unit "res://enemy.pet" at "0" [script.Enemy.func.answer]
unit "engine" at "0" [Object]
unit "library" at "0" [Task]
type Task[R] = class
type Object = class
type script.Player = class extends Object bound
decl script.Player abstract at "player-1"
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
