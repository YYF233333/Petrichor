type Item = class bound
request release(Item) take [0] releases { reply() }
request make(int) { made(Item) }
request use(Unowned[Item], Item) borrow [1] yields { used(int) }
request eat(Unowned[Item], Item) take [1] yields { eaten(int) }
contract f(Item) -> (int) { ok }

f(x: Item) -> (int) {
    let (self) = case op[eqInt](1, 1) @f#func_1 {
        true() -> op[view Unowned[Item]](x) @f#func_2
        false() -> op[view Unowned[Item]](x) @f#func_3
    } in
    op[ask use](self, x) @f#func_4
}
