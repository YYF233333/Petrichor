type Option[T] = { None(), Some(T) }
type Resource = class
type PackedScene[T] = class extends Resource
type Node = class
type Leaf = class extends Node
request sum(Array[Variant]) borrow [0] { done(int) }
request copy[Array](Array) borrow [0] { done(Array) }
request drop[Resource](Resource) take [0] releases { done() }
request drop[Array](Array) take [0] releases { done() }
request drop[Array[Variant]](Array[Variant]) take [0] releases { done() }
request drop[Dictionary](Dictionary) take [0] releases { done() }
request below(Node, Resource) borrow [0, 1] { done(int) }
contract itself(int, Array) -> (int) { ok }
contract up(Leaf, PackedScene[Node]) -> (int) { ok }
contract lent(&Array) -> (int) { ok }
contract held(Array) -> (int) { ok }
contract turned(Array) -> (Array[Variant]) { ok }
contract table(Dictionary[Variant, Variant]) -> (Dictionary) { ok }
contract maybe(PackedScene[Node]?) -> (PackedScene?) { ok }

lent(xs: &Array) -> (int) {
    op[ask sum](op[view &Array[Variant]](xs) @lent#func_1) @lent#func_2
}

held(xs: Array) -> (int) {
    op[ask sum](op[view &Array[Variant]](xs) @held#func_1) @held#func_2
}

turned(xs: Array) -> (Array[Variant]) {
    op[view Array[Variant]](op[ask copy[Array]](xs) @turned#func_1) @turned#func_2
}

table(xs: Dictionary[Variant, Variant]) -> (Dictionary) {
    op[view Dictionary](xs) @table#func_1
}

maybe(x: PackedScene[Node]?) -> (PackedScene?) {
    op[view PackedScene?](x) @maybe#func_1
}

itself(n: int, xs: Array) -> (int) {
    let (m) = op[view int](n) @itself#func_1 in
    let (ys) = op[borrow](xs) @itself#func_2 in
    let (k) = op[ask sum](op[view &Array[Variant]](op[borrow](ys) @itself#func_3) @itself#func_4) @itself#func_5 in
    op[addInt](m, k) @itself#func_6
}

up(x: Leaf, scene: PackedScene[Node]) -> (int) {
    op[ask below](op[view &Node](x) @up#func_1, op[view &Resource](scene) @up#func_2) @up#func_3
}
