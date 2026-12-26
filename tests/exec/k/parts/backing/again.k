home "res://again.pet" script.Again
unit "res://named.pet" at "0" [script.Named, member.script.Named.target]
unit "engine" at "0" [Object]
unit "library" at "0" [Task]
type Task[R] = class
type Object = class
type script.Named = class extends Object bound
type script.Again = class extends script.Named bound
decl script.Named concrete at "named-1"
decl script.Again concrete required [member.script.Named.target, member.script.Again.extra] at "again-1"
storage member.script.Named.target(script.Named): int shared empty SlotEmpty
storage member.script.Again.extra(script.Again): int shared empty SlotEmpty
contract script.Again.class.attach(Ctx, script.Again) -> () ctx sync final { ok }
contract script.Again.func.give(Ctx, script.Again) -> (int) ctx sync delta 1 { ok }
impl script.Again: class.attach = script.Again.class.attach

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
