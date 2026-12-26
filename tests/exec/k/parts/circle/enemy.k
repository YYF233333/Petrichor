home "res://enemy.pet" script.Enemy
unit "res://player.pet" at "0" [script.Player.func.armor]
unit "engine" at "0" [Object]
unit "library" at "0" [Task]
type Task[R] = class
type Object = class
type script.Enemy = class extends Object bound
decl script.Enemy abstract at "enemy-1"
contract script.Player.func.armor(Ctx, int) -> (int) ctx sync delta 1 { ok fault }
contract script.Enemy.func.answer(Ctx, int) -> (int) ctx sync delta 1 { ok fault }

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
