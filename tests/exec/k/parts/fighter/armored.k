home "res://armored.pet" script.Armored
unit "res://fighter.pet" at "0" [script.Fighter, script.Fighter.Hurts, member.script.Fighter.hp, rt.binding_live.script.Fighter, rt.binding_live.script.Fighter.Hurts, script.Fighter.class.var, script.Fighter.self.hurt, script.Fighter.Hurts.self.hurt, script.Fighter.func.hurt]
unit "engine" at "0" [Object]
unit "library" at "0" [Task, Option]
type Task[R] = class
type Option[T] = { None(), Some(T) }
type Object = class
type script.Fighter = class extends Object bound
type script.Fighter.Hurts = interface
type script.Armored = class extends script.Fighter bound implements [script.Fighter.Hurts]
decl script.Fighter concrete at "fighter-1"
decl script.Fighter.Hurts interface in script.Fighter at "hurts-1"
decl script.Armored concrete required [member.script.Armored.last] at "armored-1"
storage member.script.Fighter.hp(script.Fighter): int shared empty SlotEmpty
storage member.script.Armored.last(script.Armored): int shared empty SlotEmpty
storage rt.binding_live.script.Fighter(script.Fighter): bool ro shared empty BindingTerminated
storage rt.binding_live.script.Fighter.Hurts(script.Fighter.Hurts): bool ro shared empty BindingTerminated
contract script.Fighter.class.var(Ctx, script.Fighter) -> () ctx sync delta 0 { ok }
contract script.Fighter.self.hurt(Ctx, script.Fighter, int) -> (int) ctx sync slot delta 1 pre @rt.binding_live.script.Fighter(#1) else BindingTerminated { ok fault }
contract script.Fighter.Hurts.self.hurt(Ctx, Unowned[script.Fighter.Hurts], int) -> (int?) ctx sync slot delta 1 pre @rt.binding_live.script.Fighter.Hurts(#1) else BindingTerminated { ok fault }
contract script.Fighter.func.hurt(Ctx, script.Fighter, int) -> (int) ctx sync delta 1 { ok fault }
contract script.Armored.class.attach(Ctx, script.Armored) -> () ctx sync final { ok }
contract script.Armored.func.hurt(Ctx, script.Armored, int) -> (int) ctx sync delta 1 { ok fault }
contract script.Armored.as.hurt(Ctx, script.Armored, int) -> (int?) ctx sync delta 0 { ok fault }
impl script.Armored: script.Fighter.self.hurt = script.Armored.func.hurt
impl script.Armored: script.Fighter.Hurts.self.hurt = script.Armored.as.hurt
impl script.Armored: class.attach = script.Armored.class.attach
block script.Armored.func.hurt keep uses [ctx, self, n, base]

script.Armored.class.attach(Ctx, script.Armored) -> () {
start(ctx: Ctx, self: script.Armored):
    base: script.Fighter = pure view(self)
    call script.Fighter.class.var(ctx, base) @script.Armored#decl_1 {
        ok() -> done()
    }
done():
    end ok()
}

script.Armored.func.hurt(Ctx, script.Armored, int) -> (int) {
start(ctx: Ctx, self: script.Armored, n: int):
    base: script.Fighter = pure view(self)
    cell: Empty+int = load member.script.Fighter.hp(base)
    case cell {
        Empty() -> keep(0)
        Full(hp) -> keep(hp)
    }
keep(before: int):
    old: Empty+int = swap member.script.Armored.last(self, Full(before))
    half: int = pure divInt(n, 2)
    call script.Fighter.func.hurt(ctx, base, half) @hurt#func_3 {
        ok(r) -> done(r)
        fault(e_1) -> failed(e_1)
    }
done(left: int):
    end ok(left)
failed(e: Fault):
    end fault(e)
}

script.Armored.as.hurt(Ctx, script.Armored, int) -> (int?) {
start(ctx: Ctx, self: script.Armored, n: int):
    call script.Armored.func.hurt(ctx, self, n) @hurt#decl_2 {
        ok(r) -> done(r)
        fault(e_1) -> failed(e_1)
    }
done(left: int):
    some: int? = pure make.Some(left)
    end ok(some)
failed(e: Fault):
    end fault(e)
}
