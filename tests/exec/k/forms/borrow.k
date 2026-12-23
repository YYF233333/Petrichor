type Item = class
request release(Item) take [0] releases { reply() }
request look(Item) borrow [0] { seen(int) }
contract f(Item) -> (int) { ok }
block f seen1 uses [x_0]
block f rel2 uses [z_3]

f(Item) -> (int) {
start0(x_0: Item):
    b_1: &Item = pure borrow(x_0)
    ask look(b_1) @f#func_2 {
        seen(y_2) -> seen1(y_2)
    }
seen1(z_3: int):
    ask release(x_0) @ℓ {
        reply() -> rel2()
    }
rel2():
    end ok(z_3)
}
