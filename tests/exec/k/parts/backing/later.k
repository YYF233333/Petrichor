home "res://later.pet" script.Later
unit "res://named.pet" at "0" [script.Named]
unit "res://again.pet" at "0" [script.Again]
unit "engine" at "0" [Object]
unit "library" at "0" [Task]
type Task[R] = class
type Object = class
type script.Named = class extends Object bound
type script.Again = class extends script.Named bound
type script.Later = class extends script.Again bound
decl script.Named concrete at "named-1"
decl script.Again concrete required [member.script.Named.target, member.script.Again.extra] at "again-1"
decl script.Later concrete required [member.script.Named.target, member.script.Named.spare] at "later-1"
contract script.Later.class.attach(Ctx, script.Later) -> () ctx sync final { ok }
impl script.Later: class.attach = script.Later.class.attach

script.Later.class.attach(Ctx, script.Later) -> () {
start(ctx: Ctx, self: script.Later):
    end ok()
}
