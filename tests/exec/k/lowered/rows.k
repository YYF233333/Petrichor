type Option[T] = { None(), Some(T) }
type Item = class
storage ready[Item](Item): bool ro shared
storage ready[int](Item): bool ro shared
storage cell[Item](Item): Item? pre @ready[Item](#0) else NotReady write pre @ready[int](#0) else ReadOnly empty SlotEmpty
storage cell[int](Item): int empty SlotEmpty
request rt.fail.NotReady(Site) fails NotReady { failed(Fault) fault }
request rt.fail.ReadOnly(Site) fails ReadOnly { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request release(Item) take [0] releases { reply() }
request value.copy[Item](Item) borrow [0] { done(Item) }
request value.copy[Item?](Item?) borrow [0] { done(Item?) }
request value.drop[Item?](Item?) take [0] releases { reply() }
contract get(&Item) -> (Item?) { ok fault }
contract put(&Item, Item?) -> () { ok fault }
contract count(&Item) -> (int) { ok fault }
block get got1 uses [self_0] borrows [z_2 slot]
block get done2 uses [self_0]
block get bad3 uses [self_0]
block get bad5 uses [self_0]
block get ok7 uses [self_0] facts [@ready[Item](self_0)]
block put bad3 uses [self_0, new_1]
block put failed4 uses [new_1]
block put rel5 uses [z_6]
block put bad6 uses [self_0, new_1]
block put failed7 uses [new_1]
block put rel8 uses [z_8]
block put ok9 uses [self_0, new_1] facts [@ready[Item](self_0)]
block put ok10 uses [self_0, new_1] facts [@ready[Item](self_0), @ready[int](self_0)]
block count out1 uses [self_0]
block count got2 uses [self_0] borrows [z_2 slot]
block count None3 uses [self_0]
block count got4 uses [self_0]
block count bad5 uses [self_0]
block count Some7 uses [self_0] borrows [z_8 slot]
block count done8 uses [self_0]
block count got9 uses [self_0, z_10]
block count rel10 uses [self_0, t_13]
block count bad11 uses [self_0, z_10]
block count failed12 uses [z_10]
block count rel13 uses [z_15]
block count bad14 uses [self_0]
block count bad16 uses [self_0]
block count ok18 uses [self_0] facts [@ready[Item](self_0)]

get(&Item) -> (Item?) {
start0(self_0: &Item):
    ok_10: bool = check @ready[Item](self_0)
    case ok_10 {
        false() -> bad5()
        true() -> ok7()
    }
got1(z_2: &Item?):
    ask value.copy[Item?](z_2) @get#func_2 {
        done(y_3) -> done2(y_3)
    }
done2(z_4: Item?):
    end ok(z_4)
bad3():
    ask rt.fail.SlotEmpty(get#func_1) @get#func_1 {
        failed(y_5) -> failed4(y_5)
    }
failed4(z_6: Fault):
    end fault(z_6)
bad5():
    ask rt.fail.NotReady(get#func_1) @get#func_1 {
        failed(y_8) -> failed6(y_8)
    }
failed6(z_9: Fault):
    end fault(z_9)
ok7():
    t_1: Empty+&Item? = load cell[Item](self_0)
    case t_1 {
        Empty() -> bad3()
        Full(o_7) -> got1(o_7)
    }
}

put(&Item, Item?) -> () {
start0(self_0: &Item, new_1: Item?):
    ok_10: bool = check @ready[Item](self_0)
    case ok_10 {
        false() -> bad3()
        true() -> ok9()
    }
rel1():
    end ok()
rel2(o_3: Item?):
    ask value.drop[Item?](o_3) @ℓ {
        reply() -> rel1()
    }
bad3():
    ask rt.fail.NotReady(put#func_1) @put#func_1 {
        failed(y_5) -> failed4(y_5)
    }
failed4(z_6: Fault):
    ask value.drop[Item?](new_1) @ℓ {
        reply() -> rel5()
    }
rel5():
    end fault(z_6)
bad6():
    ask rt.fail.ReadOnly(put#func_1) @put#func_1 {
        failed(y_7) -> failed7(y_7)
    }
failed7(z_8: Fault):
    ask value.drop[Item?](new_1) @ℓ {
        reply() -> rel8()
    }
rel8():
    end fault(z_8)
ok9():
    ok_9: bool = check @ready[int](self_0)
    case ok_9 {
        false() -> bad6()
        true() -> ok10()
    }
ok10():
    old_2: Empty+Item? = swap cell[Item](self_0, Full(new_1))
    case old_2 {
        Empty() -> rel1()
        Full(o_4) -> rel2(o_4)
    }
}

count(&Item) -> (int) {
start0(self_0: &Item):
    ok_23: bool = check @ready[Item](self_0)
    case ok_23 {
        false() -> bad16()
        true() -> ok18()
    }
out1(r_24: int):
    end ok(r_24)
got2(z_2: &Item?):
    case z_2 {
        None() -> None3()
        Some(c_17) -> Some7(c_17)
    }
None3():
    t_3: Empty+int = load cell[int](self_0)
    case t_3 {
        Empty() -> bad5()
        Full(o_7) -> got4(o_7)
    }
got4(z_4: int):
    jump out1(z_4)
bad5():
    ask rt.fail.SlotEmpty(count#func_2) @count#func_2 {
        failed(y_5) -> failed6(y_5)
    }
failed6(z_6: Fault):
    end fault(z_6)
Some7(z_8: &Item):
    ask value.copy[Item](z_8) @count#func_3 {
        done(y_9) -> done8(y_9)
    }
done8(z_10: Item):
    t_11: Empty+int = load cell[int](z_10)
    case t_11 {
        Empty() -> bad11()
        Full(o_16) -> got9(o_16)
    }
got9(z_12: int):
    t_13: int = pure addInt(z_12, 1)
    ask release(z_10) @ℓ {
        reply() -> rel10()
    }
rel10():
    jump out1(t_13)
bad11():
    ask rt.fail.SlotEmpty(count#func_4) @count#func_4 {
        failed(y_14) -> failed12(y_14)
    }
failed12(z_15: Fault):
    ask release(z_10) @ℓ {
        reply() -> rel13()
    }
rel13():
    end fault(z_15)
bad14():
    ask rt.fail.SlotEmpty(count#func_1) @count#func_1 {
        failed(y_18) -> failed15(y_18)
    }
failed15(z_19: Fault):
    end fault(z_19)
bad16():
    ask rt.fail.NotReady(count#func_1) @count#func_1 {
        failed(y_21) -> failed17(y_21)
    }
failed17(z_22: Fault):
    end fault(z_22)
ok18():
    t_1: Empty+&Item? = load cell[Item](self_0)
    case t_1 {
        Empty() -> bad14()
        Full(o_20) -> got2(o_20)
    }
}
