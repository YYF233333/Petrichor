type Option[T] = { None(), Some(T) }
type Result[T, E] = { Ok(T), Err(E) }
type Task[R] = class
type CancelReason = enum { REQUESTED = 0, OWNER_FREED = 1, AWAITED_FREED = 2 }
type Settled[R] = { Finished(R), Cancelled(CancelReason) }
type Object = class
type Node = class extends Object
type RefCounted = class extends Object
type script.Named = interface
type script.Spot = class extends Node bound implements [script.Named]
type script.Item = class extends RefCounted bound
request inspect(Result[Task[RefCounted], RefCounted]) borrow [0] { done() }
contract views(Settled[script.Spot?]) -> (Settled[Node?], Settled[script.Named?]) { ok }
contract mixed(Result[Node, script.Item]) -> (Result[Object, RefCounted]) { ok }
contract lent(&Result[Task[script.Item], script.Item]) -> () { ok }

views(x: Settled[script.Spot?]) -> (Settled[Node?], Settled[script.Named?]) {
    return(op[view Settled[Node?]](x) @views#func_1, op[view Settled[script.Named?]](x) @views#func_2)
}

mixed(x: Result[Node, script.Item]) -> (Result[Object, RefCounted]) {
    op[view Result[Object, RefCounted]](x) @mixed#func_1
}

lent(x: &Result[Task[script.Item], script.Item]) -> () {
    op[ask inspect](op[view &Result[Task[RefCounted], RefCounted]](x) @lent#func_1) @lent#func_2
}
