type Option[T] = { None(), Some(T) }
type Item = class
storage ready[Item](Item): bool ro shared
storage ready[int](Item): bool ro shared
storage cell[Item](Item): Item? pre @ready[Item](#0) else NotReady write pre @ready[int](#0) else ReadOnly empty SlotEmpty
storage cell[int](Item): int empty SlotEmpty
request rt.fail.NotReady(Site) fails NotReady { failed(Fault) fault }
request rt.fail.ReadOnly(Site) fails ReadOnly { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request release(Item) take [0] releases { reply() }
request value.copy[Item](Item) borrow [0] { done(Item) }
request value.copy[Item?](Item?) borrow [0] { done(Item?) }
request value.drop[Item?](Item?) take [0] releases { reply() }
contract get(&Item) -> (Item?) { ok fault }
contract put(&Item, Item?) -> () { ok fault }
contract count(&Item) -> (int) { ok fault }

get(self: &Item) -> (Item?) {
    op[ask value.copy[Item?]](op[load cell[Item]](self) @get#func_1) @get#func_2
}

put(self: &Item, new: Item?) -> () {
    let (old) = op[swapIn cell[Item]](self, new) @put#func_1 in
    return()
}

count(self: &Item) -> (int) {
    case op[load cell[Item]](self) @count#func_1 {
        None() -> op[load cell[int]](self) @count#func_2
        Some(x) -> scope s {
            let (y) = op[ask value.copy[Item]](x) @count#func_3 in
            op[addInt](op[load cell[int]](y) @count#func_4, 1) @count#func_5
        }
    }
}
