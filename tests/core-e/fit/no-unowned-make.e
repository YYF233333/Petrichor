type Item = class bound
type Pair = (self: Unowned[Item], n: int)
request release(Item) take [0] releases { reply() }
request keep(Item) take [0] { kept(int) }
contract f(Item) -> (int) { ok }

f(x: Item) -> (int) {
    let (p) = op[make Pair](op[view Unowned[Item]](x) @f#func_1, 1) @f#func_2 in
    op[ask keep](x) @f#func_3
}
