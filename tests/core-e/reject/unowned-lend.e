type Item = class
request release(Item) take [0] releases { reply() }
request use(Item) borrow [0] { used(int) }
contract f(Unowned[Item]) -> (int) { ok }

f(self: Unowned[Item]) -> (int) {
    op[ask use](self) @f#func_1
}
