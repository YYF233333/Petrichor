type Item = class bound
type Special = class extends Item bound
request release(Item) take [0] releases { reply() }
request use(Unowned[Special]) yields { used(int) }
contract f(Item) -> (int) { ok }

f(x: Item) -> (int) {
    op[ask use](op[view Unowned[Special]](x) @f#func_1) @f#func_2
}
