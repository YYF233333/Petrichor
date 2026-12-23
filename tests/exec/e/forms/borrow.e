type Item = class
request release(Item) take [0] releases { reply() }
request look(Item) borrow [0] { seen(int) }
contract f(Item) -> (int) { ok }

f(x: Item) -> (int) {
    op[ask look](op[borrow](x) @f#func_1) @f#func_2
}
