type Option[T] = { None(), Some(T) }
type Item = class
request release(Item) take [0] releases { reply() }
request release_maybe(Item?) take [0] releases { reply() }
contract f(int) -> (Item?) { ok }

f(x: int) -> (Item?) {
    op[make Item? None]() @f#func_1
}
