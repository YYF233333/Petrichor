type Item = class
storage who(Item): Item empty SlotEmpty
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request release(Item) take [0] releases { reply() }
request use(Item) borrow [0] { used(int) }
request look(Item, int) borrow [0] { seen(int) }
contract f(&Item, Item, bool) -> (int) { ok fault }

f(self: &Item, new: Item, b: bool) -> (int) {
    let (w) = op[load who](self) @f#func_1 in
    let (n) = case b {
        true() -> op[ask use](self) @f#func_2
        false() -> 2
    } in
    op[ask look](w, n) @f#func_3
}
