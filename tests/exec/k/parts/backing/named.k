home "res://named.pet" script.Named
unit "engine" at "0" [Object]
unit "library" at "0" [Task]
type Task[R] = class
type Object = class
type script.Named = class extends Object bound
decl script.Named concrete at "named-1"
storage member.script.Named.target(script.Named): int shared empty SlotEmpty
storage member.script.Named.spare(script.Named): int shared empty SlotEmpty
contract script.Named.class.attach(Ctx, script.Named) -> () ctx sync final { ok }
impl script.Named: class.attach = script.Named.class.attach

script.Named.class.attach(Ctx, script.Named) -> () {
start(ctx: Ctx, self: script.Named):
    end ok()
}
