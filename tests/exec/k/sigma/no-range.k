type Object = class
type Node = class extends Object
type script.Message = class extends Node bound
type Task[R] = class
storage rt.task_plan(Task): Reason ro shared
storage rt.object_alive(Object): bool ro shared
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request engine.call.Object.notification(Object, int, bool) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok() }
contract script.Message.class.attach(Ctx, script.Message) -> () ctx sync final { ok fault }

script.Message.class.attach(Ctx, script.Message) -> () {
start(ctx: Ctx, self: script.Message):
    end ok()
}
