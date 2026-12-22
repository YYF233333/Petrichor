type Item = class bound
request release(Item) take [0] releases { reply() }
request use(Unowned[Item], Item) borrow [1] yields { used(int) }
request eat(Unowned[Item], Item) take [1] yields { eaten(int) }
request look(Unowned[Item]) yields { seen(int) }
contract f(Item) -> (int) { ok }
block f gone uses [self]

f(Item) -> (int) {
start(x: Item):
    self: Unowned[Item] = pure view(x)
    ask release(x) @ℓ {
        reply() -> gone()
    }
gone():
    ask look(self) @f#func_1 {
        seen(n) -> done(n)
    }
done(m: int):
    end ok(m)
}
