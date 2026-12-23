type RefCounted = class
type Item = class extends RefCounted
request object.new[Item](Type[Item]) yields { made(Item) failed(Fault) fault }
request text.of[Array[Item]](Type[Array[Item]]) { done(int) }
request release(RefCounted) take [0] releases { done() }
contract make() -> (Item) { ok fault }
contract size() -> (int) { ok fault }

make() -> (Item) {
    op[ask object.new[Item]](op[type Item]() @make#func_1) @make#func_2
}

size() -> (int) {
    op[ask text.of[Array[Item]]](op[type Array[Item]]() @size#func_1) @size#func_2
}
