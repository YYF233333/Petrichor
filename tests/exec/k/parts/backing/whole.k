type Task[R] = class
type Object = class
type script.Named = class extends Object bound
type script.Again = class extends script.Named bound
type script.Later = class extends script.Again bound
type script.Plain = class extends script.Named bound
decl script.Named concrete at "named-1"
decl script.Again concrete required [member.script.Named.target, member.script.Again.extra] at "again-1"
decl script.Later concrete required [member.script.Named.target, member.script.Named.spare] at "later-1"
decl script.Plain concrete required [member.script.Named.spare] at "plain-1"
storage member.script.Named.target(script.Named): int shared empty SlotEmpty
storage member.script.Named.spare(script.Named): int shared empty SlotEmpty
storage member.script.Again.extra(script.Again): int shared empty SlotEmpty
contract script.Named.class.attach(Ctx, script.Named) -> () ctx sync final { ok }
contract script.Again.class.attach(Ctx, script.Again) -> () ctx sync final { ok }
contract script.Again.func.give(Ctx, script.Again) -> (int) ctx sync delta 1 { ok }
contract script.Later.class.attach(Ctx, script.Later) -> () ctx sync final { ok }
contract script.Plain.class.attach(Ctx, script.Plain) -> () ctx sync final { ok }
impl script.Named: class.attach = script.Named.class.attach
impl script.Again: class.attach = script.Again.class.attach
impl script.Later: class.attach = script.Later.class.attach
impl script.Plain: class.attach = script.Plain.class.attach

script.Named.class.attach(Ctx, script.Named) -> () {
start(ctx: Ctx, self: script.Named):
    end ok()
}

script.Again.class.attach(Ctx, script.Again) -> () {
start(ctx: Ctx, self: script.Again):
    end ok()
}

script.Again.func.give(Ctx, script.Again) -> (int) {
start(ctx: Ctx, self: script.Again):
    base: script.Named = pure view(self)
    cell: Empty+int = load member.script.Named.target(base)
    case cell {
        Empty() -> done(0)
        Full(had) -> done(had)
    }
done(n: int):
    end ok(n)
}

script.Later.class.attach(Ctx, script.Later) -> () {
start(ctx: Ctx, self: script.Later):
    end ok()
}

script.Plain.class.attach(Ctx, script.Plain) -> () {
start(ctx: Ctx, self: script.Plain):
    end ok()
}
