type Item = class bound
type Special = class extends Item bound
request release(Item) take [0] releases { reply() }
request make(int) { made(Item) }
request use(Unowned[Item], Item) borrow [1] yields { used(int) }
request eat(Unowned[Item], Item) take [1] yields { eaten(int) }
request keep(Special) take [0] { kept(int) }
contract f(Special) -> (int) { ok }

f(x: Special) -> (int) {
    let (self) = op[view Unowned[Special]](x) @f#func_1 in
    let (base) = op[view Unowned[Item]](self) @f#func_2 in
    let (n) = op[ask keep](x) @f#func_3 in
    op[ask use](base, op[ask make](n) @f#func_4) @f#func_5
}
