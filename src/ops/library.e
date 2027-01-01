unit "engine" at "4.8" [Object, RefCounted, Resource, PackedScene, Script, Node]
type Object = class
type RefCounted = class extends Object
type Resource = class extends RefCounted
type WeakRef = class extends RefCounted
type PackedScene[T] = class extends Resource
type Script = class extends Resource
type Node = class extends Object
type Task[R] = class
type script.C = class extends Object bound
type script.G[X] = class extends Object bound
type script.I = interface
type script.E = enum { A = 0, B = 5 }
type CancelReason = enum { REQUESTED = 0, OWNER_FREED = 1, AWAITED_FREED = 2 }
type ConversionError = (message: String)
type Option[T] = { None(), Some(T) }
type Result[T, E] = { Ok(T), Err(E) }
type Settled[R] = { Finished(R), Cancelled(CancelReason) }
type Answer[A] = { ok(A), fault(Fault) }
prim bitNot(int) -> int
prim bitAnd(int, int) -> int
prim bitOr(int, int) -> int
prim bitXor(int, int) -> int
prim shiftLeft(int, int) -> int pre shiftOk(#1) else ShiftRange
prim shiftRight(int, int) -> int pre shiftOk(#1) else ShiftRange
prim powInt(int, int) -> int pre powOk(#0, #1) else IntPowNegative
prim addFloat(float, float) -> float
prim subFloat(float, float) -> float
prim mulFloat(float, float) -> float
prim divFloat(float, float) -> float
prim powFloat(float, float) -> float
prim negFloat(float) -> float
prim eqFloat(float, float) -> bool
prim ltFloat(float, float) -> bool
prim eqIntFloat(int, float) -> bool
prim ltIntFloat(int, float) -> bool
prim ltFloatInt(float, int) -> bool
prim leFloat(float, float) -> bool
prim leIntFloat(int, float) -> bool
prim leFloatInt(float, int) -> bool
prim posmodInt(int, int) -> int pre divisorOk(#1) else IntDivByZero
prim snapFloat(float, float) -> float
prim floatOfInt(int) -> float
prim intOfFloat(float) -> int pre floatFitsInt(#0) else FloatToInt
prim float32(float) -> float
prim wrapInt32(int) -> int
prim wrapUint8(int) -> int
prim fitsInt(int, int, int) -> bool
prim indexFrom(int, int) -> int
prim rangeHas(int, int, int) -> bool
prim insertOk(int, int) -> bool
prim enum.int[script.E](script.E) -> int
prim text.length(String) -> int
prim text.eq(String, String) -> bool
prim text.less(String, String) -> bool
prim object.same(Object, Object) -> bool
prim handle.same[T](T, T) -> bool
prim variant.isNil(Variant) -> bool
prim variant.kind(Variant) -> int
storage rt.binding_live.script.C(script.C): bool ro shared empty BindingTerminated
storage rt.not_placeholder.script.C(script.C): bool ro shared empty Placeholder
storage rt.object_alive(Object): bool ro shared
storage rt.task_plan(Task): Reason ro shared
storage rt.depth(): int ro
storage rt.shares.script.C.self.p.get(script.C): bool ro shared empty BindingTerminated
storage member.script.C.s(script.C): T shared pre @rt.binding_live.script.C(#0) else BindingTerminated empty SlotEmpty
storage leaf.script.C.s.x(script.C): T shared pre @rt.binding_live.script.C(#0) else BindingTerminated empty SlotEmpty
storage static.script.C.s(): T shared empty SlotEmpty
storage static.script.G.s[X](Type[script.G[X]]): T shared empty SlotEmpty
storage static.script.C.k(): T ro shared empty SlotEmpty
storage enum.table[script.E](): Dictionary[String, script.E] ro shared empty SlotEmpty
storage array.size[T](Array[T]): int ro shared
storage array.writable[T](Array[T]): bool ro shared
storage array.at[T](Array[T], int): T shared pre inRange(#1, @array.size[T](#0)) else IndexOutOfRange write pre @array.writable[T](#0) else ReadOnly empty ElementType
storage packed.size[P](P): int ro shared
storage packed.at[P](P, int): T shared write pre inRange(#1, @packed.size[P](#0)) else IndexOutOfRange empty IndexOutOfRange
storage dict.size[K, V](Dictionary[K, V]): int ro shared
storage dict.writable[K, V](Dictionary[K, V]): bool ro shared
storage dict.value[K, V](Dictionary[K, V], K): V? ro shared empty ElementType
storage dict.has[K, V](Dictionary[K, V], K): bool ro shared empty ElementType
storage dict.key[K, V](Dictionary[K, V], K): K? ro shared empty ElementType
request rt.fail.K(Site) fails K { failed(Fault) fault }
request rt.fail_with.K(Site, String) borrow [1] { failed(Fault) fault }
request value.copy[T](T) borrow [0] { done(T) failed(Fault) fault }
request value.drop[T](T) take [0] yields releases { done() }
request value.eq[T](T, T) borrow [0, 1] { done(bool) failed(Fault) fault }
request value.eq_to[T, S](T, S) borrow [0, 1] { done(bool) failed(Fault) fault }
request value.hash[T](T) borrow [0] { done(int) }
request value.less[T](T, T) borrow [0, 1] { done(bool) failed(Fault) fault }
request value.at_most[T](T, T) borrow [0, 1] { done(bool) failed(Fault) fault }
request value.default[T](Type[T]) yields { done(T) failed(Fault) fault }
request value.text[T](T) borrow [0] yields { done(String) failed(Fault) fault }
request value.freeze[T](T) borrow [0] { done(T) failed(Fault) fault }
request value.constant[T](T) borrow [0] { done(T) failed(Fault) fault }
request value.hand_out[T](T, bool) take [0] { done(T) failed(Fault) fault }
request value.deep_copy[T](T) borrow [0] { done(T) failed(Fault) fault }
request value.deep_copy_resources[T](T, int) borrow [0] yields { done(T) failed(Fault) fault }
request value.encode[T](T) take [0] { done(Variant) failed(Fault) fault }
request value.encode_array[T](T) take [0] { done(Array) failed(Fault) fault }
request value.encode_dict[T](T) take [0] { done(Dictionary) failed(Fault) fault }
request value.decode[T](Type[T], Variant) borrow [1] yields { done(Result[T, ConversionError]) failed(Fault) fault }
request object.hold[script.C](Unowned[script.C]) yields { done(script.C) failed(Fault) fault }
request text.concat(String, String) borrow [0, 1] { done(String) }
request text.name(String) borrow [0] { done(StringName) }
request text.path(String) borrow [0] { done(NodePath) }
request text.of_name(StringName) borrow [0] { done(String) }
request text.of_path(NodePath) borrow [0] { done(String) }
request text.char(int) { done(String) failed(Fault) fault }
request text.ord(String) borrow [0] { done(int) failed(Fault) fault }
request text.at(String, int) borrow [0] { done(String) failed(Fault) fault }
request text.format(String, Array[Variant]) borrow [0, 1] { done(String) failed(Fault) fault }
request enum.of[script.E](int) { done(script.E) failed(Fault) fault }
request array.variant(Array[Variant], int) borrow [0] pre inRange(#1, @array.size[Variant](#0)) else IndexOutOfRange { done(Variant) failed(Fault) fault }
request array.new[T](Type[T]) { done(Array[T]) }
request array.of[T](Seg[T]) take [0] { done(Array[T]) failed(Fault) fault }
request array.push[T](Array[T], T, Site) take [1] borrow [0] pre @array.writable[T](#0) else ReadOnly { done() failed(Fault) fault }
request array.admit[T](Array[T], T) take [1] borrow [0] { done(T) failed(Fault) fault }
request array.insert[T](Array[T], int, T, Site) take [2] borrow [0] pre insertOk(#1, @array.size[T](#0)) else IndexOutOfRange pre @array.writable[T](#0) else ReadOnly { done() failed(Fault) fault }
request array.copy_at[T](Array[T], Array[T], int) borrow [0, 1] pre inRange(#2, @array.size[T](#1)) else IndexOutOfRange pre @array.writable[T](#0) else ReadOnly { done() failed(Fault) fault }
request array.remove[T](Array[T], int) borrow [0] pre inRange(#1, @array.size[T](#0)) else IndexOutOfRange pre @array.writable[T](#0) else ReadOnly { done(T) failed(Fault) fault }
request array.swap_all[T](Array[T], Array[T]) take [1] borrow [0] pre @array.writable[T](#0) else ReadOnly { done(Array[T]) }
request array.duplicate[T](Array[T]) borrow [0] { done(Array[T]) failed(Fault) fault }
request array.rest[T](Array[T], int) borrow [0] { done(Seg[T]) }
request seg.located[T](Seg[T], Seg[Site]) take [0, 1] { done(Seg[T]) }
request seg.join[T](Seg[T], Seg[T]) take [0, 1] { done(Seg[T]) }
request seg.pop[T](Seg[T]) take [0] { done((T, Seg[T])?) }
request array.filtered[script.I, script.C](Array[script.I]) take [0] { done(Array[script.C]) failed(Fault) fault }
request container.bare[T](T) take [0] { done(B) failed(Fault) fault }
request array.raw[T](Array[T]) take [0] { done(Array) }
request array.freeze[T](Array[T]) borrow [0] { done() }
request packed.new[P]() { done(P) }
request packed.push[P](P, T) borrow [0, 1] { done(bool) }
request packed.insert[P](P, int, T) borrow [0, 2] pre insertOk(#1, @packed.size[P](#0)) else IndexOutOfRange { done(int) }
request packed.remove[P](P, int) borrow [0] pre inRange(#1, @packed.size[P](#0)) else IndexOutOfRange { done() }
request packed.resize[P](P, int) borrow [0] pre leInt(0, #1) else ResizeNegative { done(int) }
request packed.copy[P](P) borrow [0] { done(P) }
request packed.item[P](Array[P], int) borrow [0] pre inRange(#1, @array.size[P](#0)) else IndexOutOfRange { done(P) failed(Fault) fault }
request packed.from_array[P, S](Array[S]) borrow [0] { done(P) failed(Fault) fault }
request dict.new[K, V](Type[K], Type[V]) { done(Dictionary[K, V]) }
request dict.swap_all[K, V](Dictionary[K, V], Dictionary[K, V]) take [1] borrow [0] pre @dict.writable[K, V](#0) else ReadOnly { done(Dictionary[K, V]) }
request dict.duplicate[K, V](Dictionary[K, V]) borrow [0] { done(Dictionary[K, V]) failed(Fault) fault }
request dict.freeze[K, V](Dictionary[K, V]) borrow [0] { done() }
request dict.check_key[K, V](Dictionary[K, V], K) borrow [0, 1] { done() failed(Fault) fault }
request dict.check_empty[K, V](Dictionary[K, V]) borrow [0] { done() failed(Fault) fault }
request dict.check_source[K, V](Dictionary[K, V], Dictionary) borrow [0, 1] { done() failed(Fault) fault }
request dict.put[K, V](Dictionary[K, V], K, V, Site) take [2] borrow [0, 1] pre @dict.writable[K, V](#0) else ReadOnly { done(V?) failed(Fault) fault }
request dict.take[K, V](Dictionary[K, V], K) borrow [0, 1] pre @dict.writable[K, V](#0) else ReadOnly { taken((K?, V?)?) failed(Fault) fault }
request dict.key_refs[K, V](Dictionary[K, V]) borrow [0] { done(Array[(binding: K)]) failed(Fault) fault }
request dict.value_refs[K, V](Dictionary[K, V]) borrow [0] { done(Array[(binding: V)]) failed(Fault) fault }
request dict.keys[K, V](Dictionary[K, V]) borrow [0] { done(Array[K]) failed(Fault) fault }
request dict.values[K, V](Dictionary[K, V]) borrow [0] { done(Array[V]) failed(Fault) fault }
request dict.raw.duplicate(Dictionary) borrow [0] { done(Dictionary) failed(Fault) fault }
request dict.raw.assign(Dictionary, Dictionary) borrow [0, 1] { done() }
request dict.raw.values(Dictionary) borrow [0] { done(Array) failed(Fault) fault }
request dict.raw.key(Dictionary, Variant) borrow [0, 1] yields { done(Variant?) }
request dict.raw.get(Dictionary, Variant) borrow [0, 1] yields { done(Variant?) failed(Fault) fault }
request dict.raw.set(Dictionary, Variant, Variant) take [1, 2] borrow [0] yields { done() failed(Fault) fault }
request dict.raw.insert(Dictionary, Variant, Variant) take [1, 2] borrow [0] yields { done() failed(Fault) fault }
request dict.raw.has(Dictionary, Variant) borrow [0, 1] yields { done(bool) failed(Fault) fault }
request dict.raw.erase(Dictionary, Variant) borrow [0, 1] yields { done(bool) failed(Fault) fault }
request func.new.script.C.func.f(T) take [0] enters script.C.func.f { made(func(int) -> int) }
request func.self.script.C.func.f(T) take [0] enters script.C.func.f { made(func(int) -> int) }
request func.bind.script.C.func.f(func(int, int) -> int, int) take [0] enters script.C.func.f { made(func(int) -> int) }
request func.static.script.C.func.f() enters script.C.func.f { made(func(int) -> int) }
request func.static.script.C.self.m(script.C) borrow [0] enters script.C.self.m pre @rt.binding_live.script.C(#0) else BindingTerminated { made(func(int) -> int) }
request func.static.engine.Class.m.script.C.func.f() enters script.C.func.f { made(func(T) -> R) }
request func.static.new.script.C.script.C.func.f() enters script.C.func.f { made(func(T) -> script.C) }
request func.method.script.C.self.m(script.C) borrow [0] enters script.C.self.m pre @rt.binding_live.script.C(#0) else BindingTerminated { made(func(int) -> int) }
request func.method.engine.Class.m.script.C.func.f(Object) borrow [0] enters script.C.func.f pre @rt.object_alive(#0) else ObjectFreed { made(func(T) -> R) }
request func.to_callable[F](F) take [0] { done(Callable) }
request func.to_delivery[F](F) take [0] { done(Callable) }
request func.from_callable[F](Callable) borrow [0] { done(F?) }
request callable.call(Callable, Array) borrow [0, 1] yields { done(Variant) failed(Fault) fault }
request callable.callv(Callable, Array) borrow [0, 1] yields { done(Variant) failed(Fault) fault }
request callable.rpc(Callable, int, Array) borrow [0, 2] yields { done() failed(Fault) fault }
request signal.of.script.C.signal.s(script.C) borrow [0] { done(Signal[P]) }
request signal.engine.Class.s(Object) borrow [0] { done(Signal[P]) }
request signal.connect[P, F](Signal[P], F, int) take [1] borrow [0] yields { done() failed(Fault) fault }
request signal.connect_async[P, F](Signal[P], F, int) take [1] borrow [0] yields { done() failed(Fault) fault }
request signal.disconnect[P, F](Signal[P], F) borrow [0, 1] yields { done() failed(Fault) fault }
request signal.connected[P, F](Signal[P], F) borrow [0, 1] { done(bool) }
request signal.emit[P](Signal[P], P) borrow [0, 1] yields { done() failed(Fault) fault }
request signal.wait[P](Signal[P]) borrow [0] yields { waiting(Ticket[Answer[P]]) failed(Fault) fault }
request signal.wait_raw(Signal) borrow [0] yields { waiting(Ticket[Answer[Variant]]) failed(Fault) fault }
request signal.to_raw[P](Signal[P]) borrow [0] { done(Signal) failed(Fault) fault }
request signal.from_raw[P](Signal) borrow [0] { done(Signal[P]?) }
request signal.same_raw[P](Signal[P], Signal) borrow [0, 1] { done(bool) }
request signal.get_name[P](Signal[P]) borrow [0] { done(StringName) }
request signal.get_object[P](Signal[P]) borrow [0] { done(Object?) failed(Fault) fault }
request signal.get_object_id[P](Signal[P]) borrow [0] { done(int) }
request signal.is_null[P](Signal[P]) borrow [0] { done(bool) }
request task.start.script.C.func.f(Ctx, T) take [1] yields enters script.C.func.f { started(Task[R]) failed(Fault) fault }
request task.wait[R](Task[R]) borrow [0] yields { waiting(Ticket[Answer[R]]) failed(Fault) fault }
request task.detach[script.C](Ctx, Task, script.C) borrow [1, 2] { done() failed(Fault) fault }
request task.cancel[script.C](Ctx, Task, script.C?) borrow [1, 2] yields { done() failed(Fault) fault }
request task.settled[R](Ctx, Task[R]) borrow [1] { started(Task[Settled[R]]) failed(Fault) fault }
request task.of[P](Ctx, Signal[P]) borrow [1] yields { started(Task[P]) failed(Fault) fault }
request task.delay(Ctx, float) yields { started(Task[()]) failed(Fault) fault }
request task.all(Ctx, Array[Task]) borrow [1] { started(Task[()]) failed(Fault) fault }
request task.any(Ctx, Array[Task]) borrow [1] { started(Task[int]) failed(Fault) fault }
request rt.ensure_class[script.C](Ctx, Type[script.C]) yields { ready() failed(Fault) fault }
request export.begin.member.script.C.s[T](script.C) yields { done(T?) failed(Fault) fault }
request constant.known.static.script.C.s() { done(bool) failed(Fault) fault }
request constant.publish.static.script.C.s(T) take [0] { done() }
request object.new[script.C](Type[script.C]) yields { made(script.C) failed(Fault) fault }
request class.script[script.C](Type[script.C]) yields { done(Script) failed(Fault) fault }
request object.deliver[script.C](script.C) take [0] yields { done(script.C) failed(Fault) fault }
request object.as[script.C](Object) borrow [0] { done(script.C?) }
request object.recast[script.I, script.C](script.I) borrow [0] { done(script.C?) }
request object.call(Object, StringName, Array) borrow [0, 1, 2] yields pre @rt.object_alive(#0) else ObjectFreed { done(Variant) failed(Fault) fault }
request object.get(Object, StringName) borrow [0, 1] yields pre @rt.object_alive(#0) else ObjectFreed { done(Variant) }
request object.set(Object, StringName, Variant) borrow [0, 1, 2] yields pre @rt.object_alive(#0) else ObjectFreed { done() failed(Fault) fault }
request object.call_deferred(Object, StringName, Array) borrow [0, 1, 2] yields pre @rt.object_alive(#0) else ObjectFreed { done(Variant) failed(Fault) fault }
request object.set_deferred(Object, StringName, Variant) borrow [0, 1, 2] yields pre @rt.object_alive(#0) else ObjectFreed { done() failed(Fault) fault }
request object.emit_signal(Object, StringName, Array) borrow [0, 1, 2] yields pre @rt.object_alive(#0) else ObjectFreed { done(int) failed(Fault) fault }
request object.handles(Object, StringName) borrow [0, 1] yields pre @rt.object_alive(#0) else ObjectFreed { done(bool) }
request object.weakref(Object) borrow [0] { done(WeakRef) }
request object.weakref_get[script.C](WeakRef) borrow [0] { done(script.C?) }
request engine.call.Class.method(Object, T) borrow [0, 1] yields pre @rt.object_alive(#0) else ObjectFreed { ok(R) null(Fault) fault }
request engine.new.Node() yields { made(Node) failed(Fault) fault }
request engine.try.Class.method(Object, T) borrow [0, 1] yields { ok(Result[R, int]) failed(Fault) fault }
request engine.singleton.Name() { ok(Object) null(Fault) fault }
request engine.free(Object) borrow [0] yields { done() failed(Fault) fault }
request autoload.Name() { ok(Node) failed(Fault) fault }
request node.get[script.C](Node, NodePath) borrow [0, 1] yields pre @rt.object_alive(#0) else ObjectFreed { ok(script.C) failed(Fault) fault }
request node.find[script.C](Node, NodePath) borrow [0, 1] yields pre @rt.object_alive(#0) else ObjectFreed { ok(script.C?) failed(Fault) fault }
request node.parent[script.C](Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(script.C?) failed(Fault) fault }
request node.owner[script.C](Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(script.C?) failed(Fault) fault }
request resource.preloaded[script.C](String) borrow [0] { done(script.C) failed(Fault) fault }
request resource.load[script.C](String) borrow [0] yields { done(script.C?) failed(Fault) fault }
request scene.instantiate[script.C](PackedScene[script.C], Array) borrow [0, 1] yields { made(script.C) failed(Fault) fault }
request scene.pack[script.C](PackedScene[script.C], Node) borrow [0, 1] yields pre @rt.object_alive(#1) else ObjectFreed { done(int) }
request variant.of[T](T) take [0] { done(Variant) failed(Fault) fault }
request variant.inspect[T](T) take [0] { done(Variant) }
request variant.as[T](Type[T], Variant) borrow [1] yields { done(T?) failed(Fault) fault }
request variant.item[T](Type[T], Variant) borrow [1] yields { done(T?) failed(Fault) fault }
request variant.accept[T](Type[T], Variant) borrow [1] yields { done(T) refused(CallError) }
request variant.construct[T](Type[T], Variant) borrow [1] { done(T) failed(Fault) fault }
request variant.has_script(Variant, Script) borrow [0, 1] { done(bool) }
request rt.print(String) borrow [0] yields { done() }
request rt.print_debug(Site, String) borrow [1] yields { done() }
request rt.print_stack(Site) yields { done() }
request rt.stack(Site) { done(Array) }
request rand.below(int) { done(int) }
request rt.break(Site) yields { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.C.self.m(Ctx, script.C, int) -> (int) slot delta 1 pre @rt.binding_live.script.C(#1) else BindingTerminated { ok fault stop }
contract array.map[X, Y](Ctx, Type[X], Type[Y], &Array[X], &func(X) -> Y) -> (Array[Y]) delta 0 { ok fault stop }
contract array.filter[X](Ctx, Type[X], &Array[X], &func(X) -> bool) -> (Array[X]) delta 0 { ok fault stop }
contract array.reduce[X, U](Ctx, Type[X], Type[U], &Array[X], &func(U, X) -> U, U) -> (U) delta 0 { ok fault stop }
contract array.reduce_first[X](Ctx, Type[X], &Array[X], &func(X, X) -> X) -> (X) delta 0 { ok fault stop }
contract array.any[X](Ctx, Type[X], &Array[X], &func(X) -> bool) -> (bool) delta 0 { ok fault stop }
contract array.all[X](Ctx, Type[X], &Array[X], &func(X) -> bool) -> (bool) delta 0 { ok fault stop }
contract array.append_array[X, S](Ctx, Type[X], Type[S], &Array[X], &Array[S]) -> () delta 0 { ok fault stop }
contract array.assign[X, S](Ctx, Type[X], Type[S], &Array[X], &Array[S]) -> () delta 0 { ok fault stop }
contract array.fill[X](Ctx, Type[X], &Array[X], X) -> () delta 0 { ok fault stop }
contract array.resize[X](Ctx, Type[X], &Array[X], int) -> () delta 0 { ok fault stop }
contract array.sort[X: Ord](Ctx, Type[X], &Array[X]) -> () delta 0 { ok fault stop }
contract array.sort_custom[X](Ctx, Type[X], &Array[X], &func(X, X) -> bool) -> () delta 0 { ok fault stop }
contract array.shuffle[X](Ctx, Type[X], &Array[X]) -> () delta 0 { ok fault stop }
contract array.reverse[X](Ctx, Type[X], &Array[X]) -> () delta 0 { ok fault stop }
contract array.concat[X](Ctx, Type[X], &Array[X], &Array[X]) -> (Array[X]) delta 0 { ok fault stop }
contract array.get[X](Ctx, Type[X], &Array[X], int) -> (X?) delta 0 { ok fault stop }
contract array.item[X](Ctx, Type[X], &Array[X], int) -> (X) delta 0 { ok fault stop }
contract array.pop[X](Ctx, Type[X], &Array[X], int) -> (X?) delta 0 { ok fault stop }
contract array.extreme[X: Ord](Ctx, Type[X], &Array[X], bool) -> (X) delta 0 { ok fault stop }
contract array.range(Ctx, int, int, int) -> (Array[int]) delta 0 { ok fault stop }
contract array.as_tasks[X](Ctx, Type[X], &Array[Task[X]]) -> (Array[Task]) delta 0 { ok fault stop }
contract array.find[X, S](Ctx, Type[X], Type[S], &Array[X], &S, int) -> (int) delta 0 { ok fault stop }
contract array.rfind[X, S](Ctx, Type[X], Type[S], &Array[X], &S, int) -> (int) delta 0 { ok fault stop }
contract array.count[X, S](Ctx, Type[X], Type[S], &Array[X], &S) -> (int) delta 0 { ok fault stop }
contract array.erase[X, S](Ctx, Type[X], Type[S], &Array[X], &S) -> () delta 0 { ok fault stop }
contract packed.find[P, S](Ctx, Type[P], Type[S], &P, &S, int) -> (int) delta 0 { ok fault stop }
contract packed.rfind[P, S](Ctx, Type[P], Type[S], &P, &S, int) -> (int) delta 0 { ok fault stop }
contract packed.count[P, S](Ctx, Type[P], Type[S], &P, &S) -> (int) delta 0 { ok fault stop }
contract array.find_custom[X](Ctx, Type[X], &Array[X], &func(X) -> bool, int) -> (int) delta 0 { ok fault stop }
contract array.rfind_custom[X](Ctx, Type[X], &Array[X], &func(X) -> bool, int) -> (int) delta 0 { ok fault stop }
contract array.bsearch[X: Ord](Ctx, Type[X], &Array[X], &X, bool) -> (int) delta 0 { ok fault stop }
contract array.bsearch_custom[X](Ctx, Type[X], &Array[X], &X, &func(X, X) -> bool, bool) -> (int) delta 0 { ok fault stop }
contract array.slice[X](Ctx, Type[X], &Array[X], int, int, int, bool) -> (Array[X]) delta 0 { ok fault stop }
contract dict.lock[K, V](Ctx, Type[K], Type[V], &Dictionary[K, V], &K) -> (K) delta 0 { ok fault stop }
contract dict.has_all[K, V](Ctx, Type[K], Type[V], &Dictionary[K, V], &Array[K]) -> (bool) delta 0 { ok fault stop }
contract dict.raw.has_all(Ctx, &Dictionary, &Array) -> (bool) delta 0 { ok fault stop }
contract dict.get[K, V](Ctx, Type[K], Type[V], &Dictionary[K, V], &K) -> (V?) delta 0 { ok fault stop }
contract dict.at[K, V](Ctx, Type[K], Type[V], &Dictionary[K, V], &K) -> (V) delta 0 { ok fault stop }
contract dict.set[K, V](Ctx, Type[K], Type[V], &Dictionary[K, V], K, V) -> () delta 0 { ok fault stop }
contract dict.get_or_add[K, V: Default](Ctx, Type[K], Type[V], &Dictionary[K, V], K) -> (V) delta 0 { ok fault stop }
contract dict.get_or_put[K, V](Ctx, Type[K], Type[V], &Dictionary[K, V], K, V) -> (V) delta 0 { ok fault stop }
contract dict.erase[K, V](Ctx, Type[K], Type[V], &Dictionary[K, V], &K) -> (bool) delta 0 { ok fault stop }
contract dict.merge[K, V, J, U](Ctx, Type[K], Type[V], Type[J], Type[U], &Dictionary[K, V], &Dictionary[J, U], bool) -> () delta 0 { ok fault stop }
contract dict.assign[K, V, J, U](Ctx, Type[K], Type[V], Type[J], Type[U], &Dictionary[K, V], &Dictionary[J, U]) -> () delta 0 { ok fault stop }
contract dict.sort[K: Ord, V](Ctx, Type[K], Type[V], &Dictionary[K, V]) -> () delta 0 { ok fault stop }
contract dict.find_key[K, V, S](Ctx, Type[K], Type[V], Type[S], &Dictionary[K, V], &S) -> (K?) delta 0 { ok fault stop }
contract task.finish_task(Task) -> () ctx sync final { ok }
contract task.finish_sync(int) -> () ctx sync final { ok }
