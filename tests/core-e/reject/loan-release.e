type Option[T] = { None(), Some(T) }
type Item = class
storage who(Item): Item empty SlotEmpty
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request release(Item) take [0] releases { reply() }
request drop_maybe(Item?) take [0] releases { reply() }
request use(Item) borrow [0] { used(int) }
request look(Item, int) borrow [0] { seen(int) }
contract f(&Item, Item, bool) -> (int) { ok fault }

f(self: &Item, new: Item, b: bool) -> (int) {
    let (w) = op[load who](self) @f#func_1 in
    let (n) = scope s {
        let (y) = op[make Item? None]() @f#func_3 in
        1
    } in
    op[ask look](w, n) @f#func_2
}
