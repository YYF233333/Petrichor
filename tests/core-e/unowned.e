type Item = class bound
type Special = class extends Item bound
request release(Item) take [0] releases { reply() }
request make(int) { made(Item) }
request use(Unowned[Item], Item) borrow [1] yields { used(int) }
request eat(Unowned[Item], Item) take [1] yields { eaten(int) }
contract hit(Unowned[Item], int) -> (int) { ok }
contract attack(int) -> (int) { ok }
contract captured(&Item) -> (int) { ok }
contract scoped(int) -> (int) { ok }
contract special(Unowned[Special]) -> (int) { ok }
contract direct(Special) -> (int) { ok }

hit(self: Unowned[Item], n: int) -> (int) {
    n
}

attack(k: int) -> (int) {
    scope s {
        let (x) = op[ask make](k) @attack#func_1 in
        op[direct hit](op[view Unowned[Item]](x) @attack#func_2, op[direct hit](op[view Unowned[Item]](x) @attack#func_3, 4) @attack#func_4) @attack#func_5
    }
}

captured(item: &Item) -> (int) {
    op[direct hit](op[view Unowned[Item]](item) @captured#func_1, 2) @captured#func_2
}

scoped(k: int) -> (int) {
    scope s {
        let (x) = op[ask make](k) @scoped#func_1 in
        let (self) = op[view Unowned[Item]](x) @scoped#func_2 in
        op[ask use](self, x) @scoped#func_3
    }
}

special(self: Unowned[Special]) -> (int) {
    op[direct hit](op[view Unowned[Item]](self) @special#func_1, 3) @special#func_2
}

direct(x: Special) -> (int) {
    let (self) = op[view Unowned[Special]](x) @direct#func_1 in
    let (base) = op[view Unowned[Item]](self) @direct#func_2 in
    op[direct hit](base, 5) @direct#func_3
}
