type Item = class bound
request release(Item) take [0] releases { reply() }
request make(int) { made(Item) }
request use(Unowned[Item], Item) borrow [1] yields { used(int) }
request eat(Unowned[Item], Item) take [1] yields { eaten(int) }
contract f(Item) -> (Unowned[Item]) { ok }

f(x: Item) -> (Unowned[Item]) {
    op[view Unowned[Item]](x) @f#func_1
}
