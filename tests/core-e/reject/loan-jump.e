type Item = class
storage who(Item): Item empty SlotEmpty
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request release(Item) take [0] releases { reply() }
request use(Item) borrow [0] { used(int) }
request look(Item, int) borrow [0] { seen(int) }
contract f(&Item, Item, bool) -> (int) { ok fault }

f(self: &Item, new: Item, b: bool) -> (int) {
    let (w) = op[load who](self) @f#func_1 in
    join {
        next(n: int) = op[ask look](w, n) @f#func_2
    } in
    jump next(1)
}
