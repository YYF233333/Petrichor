type Option[T] = { None(), Some(T) }
type Item = class
type Point = (x: int, y: int)
type Named = (name: Item, at: Point)
type Mark = ()
storage pos(Item): Point empty SlotEmpty
storage who(Item): Named empty SlotEmpty
storage last(Item): Item? empty SlotEmpty
storage mark(Item): Mark empty SlotEmpty
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request release(Item) take [0] releases { reply() }
request drop_named(Named) take [0] releases { reply() }
request copy(Item) borrow [0] { done(Item) }
request use(Item) borrow [0] { used(int) }
request look(Item, Item) borrow [0, 1] { seen(int) }
contract shift(&Item, int) -> (int) { ok fault }
contract name(&Item) -> (Item) { ok fault }
contract size(&Item) -> (int) { ok fault }
contract latest(&Item) -> (int) { ok fault }
contract rename(&Item, Item) -> () { ok fault }
contract keep(&Item) -> (int) { ok fault }
contract marked(&Item, Mark) -> (Mark) { ok fault }
contract either(&Item, bool) -> (int) { ok fault }
contract settle(&Item, bool) -> (int) { ok fault }
contract total(&Item, int) -> (int) { ok fault }
block shift got1 uses [self_0, dx_1]
block shift bad2 uses [self_0, dx_1]
block name got1 uses [self_0] borrows [z_2 slot]
block name done2 uses [self_0]
block name bad3 uses [self_0]
block size got1 uses [self_0] borrows [z_2 slot]
block size used2 uses [self_0, f_4]
block size bad3 uses [self_0]
block latest out1 uses [self_0]
block latest got2 uses [self_0] borrows [z_2 slot]
block latest None3 uses [self_0]
block latest Some4 uses [self_0] borrows [z_3 slot]
block latest got5 uses [self_0, z_3] borrows [z_5 slot]
block latest seen6 uses [self_0]
block latest bad7 uses [self_0, z_3]
block latest bad9 uses [self_0]
block rename rel1 uses [self_0]
block rename rel2 uses [self_0]
block keep got1 uses [self_0] borrows [z_2 slot]
block keep done2 uses [self_0]
block keep used3 uses [self_0, z_5]
block keep used4 uses [self_0, z_5, z_7]
block keep rel5 uses [self_0, z_7, t_10]
block keep bad6 uses [self_0]
block marked got1 uses [self_0, m_1, old_2]
block marked bad2 uses [self_0, m_1, old_2]
block either got1 uses [self_0, b_1] borrows [z_3 slot]
block either out2 uses [self_0, b_1, z_3]
block either true3 uses [self_0, b_1, z_3]
block either false4 uses [self_0, b_1, z_3]
block either used5 uses [self_0, b_1, r_5]
block either bad6 uses [self_0, b_1]
block settle got1 uses [self_0, b_1] borrows [z_3 slot]
block settle out2 uses [self_0, b_1]
block settle true3 uses [self_0, b_1, z_3]
block settle used4 uses [self_0, b_1]
block settle false5 uses [self_0, b_1, z_3]
block settle got6 uses [self_0, b_1, r_7] borrows [z_9 slot]
block settle bad7 uses [self_0, b_1, r_7]
block settle bad9 uses [self_0, b_1]
block total got1 uses [self_0, k_1] borrows [z_3 slot]
block total loop_3 uses [self_0, k_1]
block total false5 uses [self_0, k_1, i_4, acc_5]
block total true6 uses [self_0, k_1, i_4, acc_5]
block total got7 uses [self_0, k_1, i_4, acc_5] borrows [z_8 slot]
block total used8 uses [self_0, k_1, i_4, acc_5, t_9]
block total bad9 uses [self_0, k_1, i_4, acc_5]
block total used11 uses [self_0, k_1]
block total bad12 uses [self_0, k_1]

shift(&Item, int) -> (int) {
start0(self_0: &Item, dx_1: int):
    t_2: Empty+Point = load pos(self_0)
    case t_2 {
        Empty() -> bad2()
        Full(o_12) -> got1(o_12)
    }
got1(z_3: Point):
    f_4: int = pure field.x[Point](z_3)
    t_5: int = pure addInt(f_4, dx_1)
    f_6: int = pure field.y[Point](z_3)
    t_7: Point = pure make(t_5, f_6)
    old_8: Empty+Point = swap pos(self_0, Full(t_7))
    f_9: int = pure field.y[Point](z_3)
    end ok(f_9)
bad2():
    ask rt.fail.SlotEmpty(shift#func_1) @shift#func_1 {
        failed(y_10) -> failed3(y_10)
    }
failed3(z_11: Fault):
    end fault(z_11)
}

name(&Item) -> (Item) {
start0(self_0: &Item):
    t_1: Empty+&Named = load who(self_0)
    case t_1 {
        Empty() -> bad3()
        Full(o_8) -> got1(o_8)
    }
got1(z_2: &Named):
    f_3: &Item = pure field.name[Named](z_2)
    ask copy(f_3) @name#func_3 {
        done(y_4) -> done2(y_4)
    }
done2(z_5: Item):
    end ok(z_5)
bad3():
    ask rt.fail.SlotEmpty(name#func_1) @name#func_1 {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    end fault(z_7)
}

size(&Item) -> (int) {
start0(self_0: &Item):
    t_1: Empty+&Named = load who(self_0)
    case t_1 {
        Empty() -> bad3()
        Full(o_11) -> got1(o_11)
    }
got1(z_2: &Named):
    f_3: Point = pure field.at[Named](z_2)
    f_4: int = pure field.y[Point](f_3)
    f_5: &Item = pure field.name[Named](z_2)
    ask use(f_5) @size#func_5 {
        used(y_6) -> used2(y_6)
    }
used2(z_7: int):
    t_8: int = pure addInt(z_7, f_4)
    end ok(t_8)
bad3():
    ask rt.fail.SlotEmpty(size#func_1) @size#func_1 {
        failed(y_9) -> failed4(y_9)
    }
failed4(z_10: Fault):
    end fault(z_10)
}

latest(&Item) -> (int) {
start0(self_0: &Item):
    t_1: Empty+&Item? = load last(self_0)
    case t_1 {
        Empty() -> bad9()
        Full(o_15) -> got2(o_15)
    }
out1(r_16: int):
    end ok(r_16)
got2(z_2: &Item?):
    case z_2 {
        None() -> None3()
        Some(c_12) -> Some4(c_12)
    }
None3():
    jump out1(0)
Some4(z_3: &Item):
    t_4: Empty+&Named = load who(self_0)
    case t_4 {
        Empty() -> bad7()
        Full(o_11) -> got5(o_11)
    }
got5(z_5: &Named):
    f_6: &Item = pure field.name[Named](z_5)
    ask look(z_3, f_6) @latest#func_4 {
        seen(y_7) -> seen6(y_7)
    }
seen6(z_8: int):
    jump out1(z_8)
bad7():
    ask rt.fail.SlotEmpty(latest#func_2) @latest#func_2 {
        failed(y_9) -> failed8(y_9)
    }
failed8(z_10: Fault):
    end fault(z_10)
bad9():
    ask rt.fail.SlotEmpty(latest#func_1) @latest#func_1 {
        failed(y_13) -> failed10(y_13)
    }
failed10(z_14: Fault):
    end fault(z_14)
}

rename(&Item, Item) -> () {
start0(self_0: &Item, new_1: Item):
    t_2: Point = pure make(0, 0)
    t_3: Named = pure make(new_1, t_2)
    old_4: Empty+Named = swap who(self_0, Full(t_3))
    case old_4 {
        Empty() -> rel1()
        Full(o_6) -> rel2(o_6)
    }
rel1():
    end ok()
rel2(o_5: Named):
    ask drop_named(o_5) @ℓ {
        reply() -> rel1()
    }
}

keep(&Item) -> (int) {
start0(self_0: &Item):
    t_1: Empty+&Named = load who(self_0)
    case t_1 {
        Empty() -> bad6()
        Full(o_13) -> got1(o_13)
    }
got1(z_2: &Named):
    f_3: &Item = pure field.name[Named](z_2)
    ask copy(f_3) @keep#func_3 {
        done(y_4) -> done2(y_4)
    }
done2(z_5: Item):
    ask use(z_5) @keep#func_4 {
        used(y_6) -> used3(y_6)
    }
used3(z_7: int):
    ask use(z_5) @keep#func_5 {
        used(y_8) -> used4(y_8)
    }
used4(z_9: int):
    t_10: int = pure addInt(z_7, z_9)
    ask release(z_5) @ℓ {
        reply() -> rel5()
    }
rel5():
    end ok(t_10)
bad6():
    ask rt.fail.SlotEmpty(keep#func_1) @keep#func_1 {
        failed(y_11) -> failed7(y_11)
    }
failed7(z_12: Fault):
    end fault(z_12)
}

marked(&Item, Mark) -> (Mark) {
start0(self_0: &Item, m_1: Mark):
    old_2: Empty+Mark = swap mark(self_0, Full(m_1))
    t_3: Empty+Mark = load mark(self_0)
    case t_3 {
        Empty() -> bad2()
        Full(o_7) -> got1(o_7)
    }
got1(z_4: Mark):
    end ok(z_4)
bad2():
    ask rt.fail.SlotEmpty(marked#func_2) @marked#func_2 {
        failed(y_5) -> failed3(y_5)
    }
failed3(z_6: Fault):
    end fault(z_6)
}

either(&Item, bool) -> (int) {
start0(self_0: &Item, b_1: bool):
    t_2: Empty+&Named = load who(self_0)
    case t_2 {
        Empty() -> bad6()
        Full(o_12) -> got1(o_12)
    }
got1(z_3: &Named):
    case b_1 {
        true() -> true3()
        false() -> false4()
    }
out2(r_5: int):
    f_6: &Item = pure field.name[Named](z_3)
    ask use(f_6) @either#func_4 {
        used(y_7) -> used5(y_7)
    }
true3():
    t_4: int = pure addInt(1, 2)
    jump out2(t_4)
false4():
    end ok(0)
used5(z_8: int):
    t_9: int = pure addInt(r_5, z_8)
    end ok(t_9)
bad6():
    ask rt.fail.SlotEmpty(either#func_1) @either#func_1 {
        failed(y_10) -> failed7(y_10)
    }
failed7(z_11: Fault):
    end fault(z_11)
}

settle(&Item, bool) -> (int) {
start0(self_0: &Item, b_1: bool):
    t_2: Empty+&Named = load who(self_0)
    case t_2 {
        Empty() -> bad9()
        Full(o_18) -> got1(o_18)
    }
got1(z_3: &Named):
    case b_1 {
        true() -> true3()
        false() -> false5()
    }
out2(r_7: int):
    t_8: Empty+&Named = load who(self_0)
    case t_8 {
        Empty() -> bad7()
        Full(o_15) -> got6(o_15)
    }
true3():
    f_4: &Item = pure field.name[Named](z_3)
    ask use(f_4) @settle#func_3 {
        used(y_5) -> used4(y_5)
    }
used4(z_6: int):
    jump out2(z_6)
false5():
    jump out2(0)
got6(z_9: &Named):
    f_10: Point = pure field.at[Named](z_9)
    f_11: int = pure field.x[Point](f_10)
    t_12: int = pure addInt(r_7, f_11)
    end ok(t_12)
bad7():
    ask rt.fail.SlotEmpty(settle#func_4) @settle#func_4 {
        failed(y_13) -> failed8(y_13)
    }
failed8(z_14: Fault):
    end fault(z_14)
bad9():
    ask rt.fail.SlotEmpty(settle#func_1) @settle#func_1 {
        failed(y_16) -> failed10(y_16)
    }
failed10(z_17: Fault):
    end fault(z_17)
}

total(&Item, int) -> (int) {
start0(self_0: &Item, k_1: int):
    t_2: Empty+&Named = load who(self_0)
    case t_2 {
        Empty() -> bad12()
        Full(o_22) -> got1(o_22)
    }
got1(z_3: &Named):
    f_17: &Item = pure field.name[Named](z_3)
    ask use(f_17) @total#func_9 {
        used(y_18) -> used11(y_18)
    }
out2():
    jump out2()
loop_3(i_4: int, acc_5: int):
    t_6: bool = pure ltInt(i_4, k_1)
    case t_6 {
        false() -> false5()
        true() -> true6()
    }
out4():
    jump out4()
false5():
    end ok(acc_5)
true6():
    t_7: Empty+&Named = load who(self_0)
    case t_7 {
        Empty() -> bad9()
        Full(o_16) -> got7(o_16)
    }
got7(z_8: &Named):
    t_9: int = pure addInt(i_4, 1)
    f_10: &Item = pure field.name[Named](z_8)
    ask use(f_10) @total#func_6 {
        used(y_11) -> used8(y_11)
    }
used8(z_12: int):
    t_13: int = pure addInt(acc_5, z_12)
    jump loop_3(t_9, t_13)
bad9():
    ask rt.fail.SlotEmpty(total#func_3) @total#func_3 {
        failed(y_14) -> failed10(y_14)
    }
failed10(z_15: Fault):
    end fault(z_15)
used11(z_19: int):
    jump loop_3(0, z_19)
bad12():
    ask rt.fail.SlotEmpty(total#func_1) @total#func_1 {
        failed(y_20) -> failed13(y_20)
    }
failed13(z_21: Fault):
    end fault(z_21)
}
