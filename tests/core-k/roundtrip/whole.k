home "res://b \"c\".pet" script.A
unit "engine" at "4.8" [Object, Node]
unit "res://a \"b\".pet" at "0" []
unit "library" at "0" [Task]
type Task[R] = class
type Object = class
type Node = class extends Object
type Hit = interface
type Heal[X] = interface extends [Hit]
type script.A[X] = class extends Node bound implements [Heal[X]]
type script.B = class extends script.A[int] bound
type script.Pose = (at: Vector2, tags: Array[String])
type script.Order = { Idle(), Give(item: Node, count: int) }
type script.Side = enum { LEFT = 0, RIGHT = -5 }
type Key = enum open { KEY_A = 65 }
type None_ = enum { }
decl script.A abstract required [member.script.A.left @walk#func_1, member.script.A.right] at "0123456789abcdef"
decl script.B concrete in script.A at ""
decl Hit interface at "7f"
prim floatOfInt(int) -> float
prim shiftLeft(int, int) -> int pre shiftOk(#1) else ShiftRange
prim same[func() -> int](func() -> int, func() -> int) -> bool
storage array.size[X](Array[X]): int ro shared
storage array.at[X](Array[X], int): X shared pre inRange(#1, @array.size[X](#0)) else IndexOutOfRange write pre @array.writable[X](#0) else ReadOnly empty ElementType
storage array.writable[X](Array[X]): bool ro shared
request value.drop[X](Type[X], X) take [1] yields releases { done() }
request func.new.leaf(int) enters leaf { made(func(int, int =, ...Array[X]) -> ()) }
request rt.fail.Bad(Site) fails Bad { failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract leaf(Ctx, int) -> (int) delta 0 { ok }
contract slot.Hit.hit(Ctx, Unowned[Hit], { A0(), A1(int), A2(int, Seg[int]) }) -> (int) slot delta 1 pre @live(#1) else BindingTerminated { ok fault stop }
contract walk[X: Default & Ord, Y](Ctx, Type[X], &script.Pose, func(...int) -> int) -> (X) { ok }
inst walk[int, func() -> int](Ctx, Type[int], &script.Pose, func(...int) -> int) -> (int)
impl script.A: slot.Hit.hit = leaf
impl script.Pose: default.tags = leaf
impl script.A: default.go._1 = script.A.func.go.var._1
property script.A: "Motion, \"x\"" [64, 0] "motion_"
property script.A: "speed" [4102, 1] "0,10,0.1"
rpc script.A: go 2
rpc script.A: local 1 local true transfer 0 channel -3
rpc script.A: transfer 1 local false channel 9223372036854775807
rpc script.A: 受伤 2 transfer 2
block walk loop uses [t] facts [q(@array.size[int](xs), 0x7ff0000000000000)] borrows [p caller, s slot, y of t]

walk[X: Default & Ord, Y](Ctx, Type[X], &script.Pose, func(...int) -> int) -> (X) {
start(c: Ctx, w: Type[X], p: &script.Pose, f: func(...int) -> int):
    t: String = pure text("tab\t \\ \u{1}", &"name", ^"A/B", 0x3ff8000000000000)
    d: Type[Array[X]] = pure type(w)
    at: Vector2 = pure field.at(p)
    first: int = pure field._0(at)
    o: script.Order = pure make.Give(at, 1)
    q: script.Pose = pure make(at, t)
    y: &script.Pose = pure borrow(q)
    n: int = load array.size[int](t)
    call dispatch slot.Hit.hit[int](c, o) @walk#func_1 {
        ok(r) -> loop(r)
    }
loop(r: int):
    call f(c, r) @walk#func_1 {
        ok(z) -> done(z)
    }
done(z: int):
    call leaf(c, z) @walk#func_1 {
        ok(v) -> loop(v)
    }
}
