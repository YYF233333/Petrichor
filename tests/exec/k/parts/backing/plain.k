home "res://plain.pet" script.Plain
unit "res://named.pet" at "0" [script.Named]
unit "engine" at "0" [Object]
unit "library" at "0" [Task]
type Task[R] = class
type Object = class
type script.Named = class extends Object bound
type script.Plain = class extends script.Named bound
decl script.Named concrete at "named-1"
decl script.Plain concrete required [member.script.Named.spare] at "plain-1"
contract script.Plain.class.attach(Ctx, script.Plain) -> () ctx sync final { ok }
impl script.Plain: class.attach = script.Plain.class.attach

script.Plain.class.attach(Ctx, script.Plain) -> () {
start(ctx: Ctx, self: script.Plain):
    end ok()
}
