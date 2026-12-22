type Item = class bound
request release(Item) take [0] releases { reply() }
request make(int) { made(Item) }
request use(Unowned[Item], Item) borrow [1] yields { used(int) }
request eat(Unowned[Item], Item) take [1] yields { eaten(int) }
contract f(Item) -> (int) { ok }

f(x: Item) -> (int) {
    let (self) = op[view Unowned[Item]](x) @f#func_1 in
    let (y) = x in
    let (n) = op[ask eat](op[view Unowned[Item]](y) @f#func_2, op[ask make](1) @f#func_3) @f#func_4 in
    scope s {
        let (z) = op[ask make](2) @f#func_5 in
        let (w) = replace(y, z) in
        op[ask use](self, w) @f#func_6
    }
}
