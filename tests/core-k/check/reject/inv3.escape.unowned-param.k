type Item = class bound
request release(Item) take [0] releases { reply() }
request use(Unowned[Item], Item) borrow [1] yields { used(int) }
request eat(Unowned[Item], Item) take [1] yields { eaten(int) }
request look(Unowned[Item]) yields { seen(int) }
contract f(Item) -> (int) { ok }
block f next uses [x]

f(Item) -> (int) {
start(x: Item):
    self: Unowned[Item] = pure view(x)
    jump next(self)
next(other: Unowned[Item]):
    ask eat(other, x) @f#func_1 {
        eaten(n) -> done(n)
    }
done(m: int):
    end ok(m)
}
