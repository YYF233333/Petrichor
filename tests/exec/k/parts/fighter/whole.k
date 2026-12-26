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
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
contract script.Fighter.class.var(Ctx, script.Fighter) -> () ctx sync delta 0 { ok }
contract script.Fighter.class.attach(Ctx, script.Fighter) -> () ctx sync final { ok }
contract script.Fighter.self.hurt(Ctx, script.Fighter, int) -> (int) ctx sync slot delta 1 pre @rt.binding_live.script.Fighter(#1) else BindingTerminated { ok fault }
contract script.Fighter.Hurts.self.hurt(Ctx, Unowned[script.Fighter.Hurts], int) -> (int?) ctx sync slot delta 1 pre @rt.binding_live.script.Fighter.Hurts(#1) else BindingTerminated { ok fault }
contract script.Fighter.func.hurt(Ctx, script.Fighter, int) -> (int) ctx sync delta 1 { ok fault }
contract script.Fighter.func.through(Ctx, &script.Fighter.Hurts, int) -> (int?) ctx sync delta 1 { ok fault }
contract script.Fighter.extends.hurt(Ctx, script.Fighter, int) -> (int) ctx sync final { ok fault }
contract script.Armored.class.attach(Ctx, script.Armored) -> () ctx sync final { ok }
contract script.Armored.func.hurt(Ctx, script.Armored, int) -> (int) ctx sync delta 1 { ok fault }
contract script.Armored.as.hurt(Ctx, script.Armored, int) -> (int?) ctx sync delta 0 { ok fault }
impl script.Fighter: script.Fighter.self.hurt = script.Fighter.func.hurt
impl script.Fighter: class.attach = script.Fighter.class.attach
impl script.Fighter: extends.hurt = script.Fighter.extends.hurt
impl script.Armored: script.Fighter.self.hurt = script.Armored.func.hurt
impl script.Armored: script.Fighter.Hurts.self.hurt = script.Armored.as.hurt
impl script.Armored: class.attach = script.Armored.class.attach
block script.Fighter.func.hurt take uses [self, n]
block script.Fighter.func.through there uses [ctx, seen, n] facts [@rt.binding_live.script.Fighter.Hurts(seen)]
block script.Fighter.extends.hurt there uses [ctx, self, n] facts [@rt.binding_live.script.Fighter(self)]
block script.Armored.func.hurt keep uses [ctx, self, n, base]

script.Fighter.class.var(Ctx, script.Fighter) -> () {
start(ctx: Ctx, self: script.Fighter):
    old: Empty+int = swap member.script.Fighter.hp(self, Full(1000))
    end ok()
}

script.Fighter.class.attach(Ctx, script.Fighter) -> () {
start(ctx: Ctx, self: script.Fighter):
    call script.Fighter.class.var(ctx, self) @script.Fighter#decl_1 {
        ok() -> done()
    }
done():
    end ok()
}

script.Fighter.func.hurt(Ctx, script.Fighter, int) -> (int) {
start(ctx: Ctx, self: script.Fighter, n: int):
    cell: Empty+int = load member.script.Fighter.hp(self)
    case cell {
        Empty() -> take(0)
        Full(hp) -> take(hp)
    }
take(had: int):
    left: int = pure subInt(had, n)
    old: Empty+int = swap member.script.Fighter.hp(self, Full(left))
    end ok(left)
}

script.Fighter.func.through(Ctx, &script.Fighter.Hurts, int) -> (int?) {
start(ctx: Ctx, x: &script.Fighter.Hurts, n: int):
    seen: Unowned[script.Fighter.Hurts] = pure view(x)
    live: bool = check @rt.binding_live.script.Fighter.Hurts(seen)
    case live {
        false() -> gone()
        true() -> there()
    }
gone():
    ask rt.fail.BindingTerminated(through#func_1) @through#func_1 {
        failed(e_1) -> failed(e_1)
    }
there():
    call dispatch script.Fighter.Hurts.self.hurt(ctx, seen, n) @through#func_1 {
        ok(r) -> done(r)
        fault(e_2) -> failed(e_2)
    }
done(left: int?):
    end ok(left)
failed(e: Fault):
    end fault(e)
}

script.Fighter.extends.hurt(Ctx, script.Fighter, int) -> (int) {
start(ctx: Ctx, self: script.Fighter, n: int):
    live: bool = check @rt.binding_live.script.Fighter(self)
    case live {
        false() -> gone()
        true() -> there()
    }
gone():
    ask rt.fail.BindingTerminated(hurt#decl_2) @hurt#decl_2 {
        failed(e_1) -> failed(e_1)
    }
there():
    call dispatch script.Fighter.self.hurt(ctx, self, n) @hurt#decl_2 {
        ok(r) -> done(r)
        fault(e_2) -> failed(e_2)
    }
done(left: int):
    end ok(left)
failed(e: Fault):
    end fault(e)
}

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
