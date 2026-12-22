type Item = class bound
type Special = class extends Item bound
request release(Item) take [0] releases { reply() }
request look(Unowned[Special]) yields { seen(int) }
contract f(Item) -> (int) { ok }

f(Item) -> (int) {
start(x: Item):
    self: Unowned[Special] = pure view(x)
    ask look(self) @f#func_1 {
        seen(n) -> done(n)
    }
done(m: int):
    end ok(m)
}
