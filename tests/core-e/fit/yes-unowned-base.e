type Item = class bound
type Special = class extends Item bound
request release(Item) take [0] releases { reply() }
request use(Unowned[Item]) yields { used(int) }
contract f(&Special) -> (int) { ok }
contract g(Unowned[Special]) -> (int) { ok }

f(x: &Special) -> (int) {
    join {
        after(self: Unowned[Item]) = op[ask use](self) @f#func_2
    } in
    jump after(op[view Unowned[Item]](x) @f#func_1)
}

g(self: Unowned[Special]) -> (int) {
    op[ask use](op[view Unowned[Item]](self) @g#func_1) @g#func_2
}
