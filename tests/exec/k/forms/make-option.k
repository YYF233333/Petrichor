type Option[T] = { None(), Some(T) }
type Item = class
request release(Item) take [0] releases { reply() }
request release_maybe(Item?) take [0] releases { reply() }
contract f(int) -> (Item?) { ok }

f(int) -> (Item?) {
start0(x_0: int):
    t_1: Item? = pure make.None()
    end ok(t_1)
}
