type Option[T] = { None(), Some(T) }
type Item = class
request release(Item) take [0] releases { reply() }
request release_maybe(Item?) take [0] releases { reply() }
contract f(Item?) -> (int) { ok }

f(Item?) -> (int) {
start0(x_0: Item?):
    case x_0 {
        None() -> None2()
        Some(c_2) -> Some3(c_2)
    }
out1():
    jump out1()
None2():
    end ok(0)
Some3(z_1: Item):
    ask release(z_1) @ℓ {
        reply() -> rel4()
    }
rel4():
    end ok(1)
}
