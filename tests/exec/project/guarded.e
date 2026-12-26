type Task[R] = class
type Object = class
type Node = class extends Object
type script.Guarded = class extends Node bound
request array.new[script.Guarded](Type[script.Guarded]) { done(Array[script.Guarded]) }
request value.drop[Array[script.Guarded]](Array[script.Guarded]) take [0] yields releases { done() }
contract script.Guarded.extends.fresh(Ctx, script.Guarded) -> (Array[script.Guarded]) ctx sync final { ok fault }

script.Guarded.extends.fresh(ctx: Ctx, self: script.Guarded) -> (Array[script.Guarded]) {
    op[ask array.new[script.Guarded]](op[type script.Guarded]() @m#func_1) @m#func_1
}
