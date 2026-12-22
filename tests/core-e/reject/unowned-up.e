type Item = class bound
type Special = class extends Item bound
request release(Item) take [0] releases { reply() }
request make(int) { made(Item) }
request use(Unowned[Item], Item) borrow [1] yields { used(int) }
request eat(Unowned[Item], Item) take [1] yields { eaten(int) }
request look(Unowned[Special]) yields { seen(int) }
contract f(Item) -> (int) { ok }

f(x: Item) -> (int) {
    op[ask look](op[view Unowned[Special]](x) @f#func_1) @f#func_2
}
