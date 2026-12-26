type Option[T] = { None(), Some(T) }
type Item = class
type Point = (x: int, y: int)
type Owned = (held: Item, plain: int)
type Nest = (first: Owned, flag: bool, last: Owned)
type Pair[A, B] = (a: A, b: B)
storage home(Point): Item
request release(Item) take [0] releases { reply() }
request drop_owned(Owned) take [0] releases { reply() }
request drop_nest(Nest) take [0] releases { reply() }
request drop_maybe(Item?) take [0] releases { reply() }
request drop_deep(Item??) take [0] releases { reply() }
request drop_pair(Pair[Item?, int]) take [0] releases { reply() }
request make(int) { made(Item) }
request use(Item) borrow [0] yields { used(int) }
request look(Owned) borrow [0] yields { seen(int) }
request locate(int) { at(Point) failed(Fault) fault }
request find(int) yields { found(Pair[Item?, int]) }
contract swing(int) -> (Point) { ok }
contract turn(int, Point, int) -> (Point, int) { ok }
contract somes(int) -> (int) { ok }
contract hold(int) -> (int) { ok }
contract nest(int, Item) -> (Nest) { ok }
contract inner(Nest) -> (int) { ok }
contract open(Nest) -> (Item) { ok }
contract reach(int) -> (int) { ok }
contract deep(int) -> (Item??) { ok }
contract depth(Item??) -> (int) { ok }
contract counts(int??) -> (int) { ok }
contract generic(Pair[Item?, int]) -> (Pair[int, Item?]) { ok }
contract move(int, Item) -> (int) { ok }
contract asked(int) -> (int) { ok fault }
contract found(int) -> (Item?) { ok }
block swing loop_2 uses [n_0]
block swing false4 uses [n_0, i_1, p_2]
block swing true5 uses [n_0, i_1, p_2]
block turn loop_2 uses [n_0, q_1, b_2]
block turn false4 uses [n_0, q_1, b_2, i_3, p_4, a_5]
block turn true5 uses [n_0, q_1, b_2, i_3, p_4, a_5]
block somes loop_2 uses [n_0]
block somes false4 uses [n_0, i_1, acc_2, last_3]
block somes None6 uses [n_0, i_1, acc_2, last_3]
block somes Some7 uses [n_0, i_1, acc_2, last_3]
block somes true8 uses [n_0, i_1, acc_2, last_3]
block somes out9 uses [n_0, i_1, acc_2, last_3]
block somes None10 uses [n_0, i_1, acc_2, last_3]
block somes Some11 uses [n_0, i_1, acc_2, last_3]
block somes out12 uses [n_0, i_1, acc_2, last_3, r_11]
block somes None13 uses [n_0, i_1, acc_2, last_3, r_11]
block somes Some14 uses [n_0, i_1, acc_2, last_3, r_11]
block hold loop_2 uses [n_0]
block hold false4 uses [n_0, i_1, acc_2]
block hold true5 uses [n_0, i_1, acc_2]
block hold made6 uses [n_0, i_1, acc_2, t_4]
block hold seen7 uses [n_0, i_1, acc_2, t_7, t_4]
block hold used8 uses [n_0, i_1, acc_2, t_7, z_9, t_4]
block hold rel9 uses [n_0, i_1, acc_2, t_4, t_13]
block nest made1 uses [n_0, a_1]
block inner seen1 uses [v_0, f_1]
block inner used2 uses [v_0, f_1, z_3]
block inner rel3 uses [t_10]
block open fields4 uses [z_2, z_3]
block open false6 uses [z_2, z_3, z_4, z_5]
block open rel7 uses [z_4]
block open true8 uses [z_2, z_3, z_4, z_5]
block open fields10 uses [z_2, z_4, z_5]
block open rel11 uses [z_6]
block reach made1 uses [n_0]
block reach ok2 uses [n_0]
block reach ok3 uses [n_0]
block deep out1 uses [n_0]
block deep true2 uses [n_0]
block deep false3 uses [n_0]
block deep out4 uses [n_0]
block deep true5 uses [n_0]
block deep false6 uses [n_0]
block deep made7 uses [n_0]
block depth out1 uses [v_0]
block depth None2 uses [v_0]
block depth Some3 uses [v_0] borrows [z_2 of v_0]
block depth out4 uses [v_0, z_2]
block depth None5 uses [v_0, z_2]
block depth Some6 uses [v_0, z_2] borrows [z_3 of v_0]
block depth used7 uses [v_0, z_2, z_3]
block depth rel8 uses [r_9]
block counts None2 uses [v_0]
block counts Some3 uses [v_0]
block counts None5 uses [v_0, z_1]
block counts Some6 uses [v_0, z_1]
block move out1 uses [k_0, t_2, old_3]
block move Empty2 uses [k_0, t_2, old_3]
block move Full3 uses [k_0, t_2, old_3] borrows [z_6 of old_3]
block move used4 uses [k_0, t_2, old_3, z_6]
block move rel5 uses [r_10]
block move rel6 uses [r_10]
block asked at1 uses [n_0]
block found found2 uses [n_0]
block found fields3 uses [n_0]

swing(int) -> (Point) {
start0(n_0: int):
    t_9: Point = pure make(3, 4)
    jump loop_2(0, t_9)
out1():
    jump out1()
loop_2(i_1: int, p_2: Point):
    t_3: bool = pure ltInt(i_1, n_0)
    case t_3 {
        false() -> false4()
        true() -> true5()
    }
out3():
    jump out3()
false4():
    end ok(p_2)
true5():
    t_4: int = pure addInt(i_1, 1)
    f_5: int = pure field.y[Point](p_2)
    f_6: int = pure field.x[Point](p_2)
    t_7: int = pure addInt(f_6, i_1)
    t_8: Point = pure make(f_5, t_7)
    jump loop_2(t_4, t_8)
}

turn(int, Point, int) -> (Point, int) {
start0(n_0: int, q_1: Point, b_2: int):
    jump loop_2(0, q_1, b_2)
out1():
    jump out1()
loop_2(i_3: int, p_4: Point, a_5: int):
    t_6: bool = pure ltInt(i_3, n_0)
    case t_6 {
        false() -> false4()
        true() -> true5()
    }
out3():
    jump out3()
false4():
    end ok(p_4, a_5)
true5():
    t_7: int = pure addInt(i_3, 1)
    f_8: int = pure field.y[Point](p_4)
    t_9: Point = pure make(f_8, a_5)
    f_10: int = pure field.x[Point](p_4)
    jump loop_2(t_7, t_9, f_10)
}

somes(int) -> (int) {
start0(n_0: int):
    t_18: int? = pure make.None()
    jump loop_2(0, 0, t_18)
out1():
    jump out1()
loop_2(i_1: int, acc_2: int, last_3: int?):
    t_4: bool = pure ltInt(i_1, n_0)
    case t_4 {
        false() -> false4()
        true() -> true8()
    }
out3():
    jump out3()
false4():
    case last_3 {
        None() -> None6()
        Some(c_7) -> Some7(c_7)
    }
out5():
    jump out5()
None6():
    end ok(acc_2)
Some7(z_5: int):
    t_6: int = pure addInt(acc_2, z_5)
    end ok(t_6)
true8():
    case last_3 {
        None() -> None10()
        Some(c_10) -> Some11(c_10)
    }
out9(r_11: int):
    case last_3 {
        None() -> None13()
        Some(c_15) -> Some14(c_15)
    }
None10():
    jump out9(acc_2)
Some11(z_8: int):
    t_9: int = pure addInt(acc_2, z_8)
    jump out9(t_9)
out12(r_16: int?):
    t_17: int = pure addInt(i_1, 1)
    jump loop_2(t_17, r_11, r_16)
None13():
    t_12: int? = pure make.Some(i_1)
    jump out12(t_12)
Some14(z_13: int):
    t_14: int? = pure make.None()
    jump out12(t_14)
}

hold(int) -> (int) {
start0(n_0: int):
    jump loop_2(0, 0)
out1():
    jump out1()
loop_2(i_1: int, acc_2: int):
    t_3: bool = pure ltInt(i_1, n_0)
    case t_3 {
        false() -> false4()
        true() -> true5()
    }
out3():
    jump out3()
false4():
    end ok(acc_2)
true5():
    t_4: int = pure addInt(i_1, 1)
    ask make(i_1) @hold#func_3 {
        made(y_5) -> made6(y_5)
    }
made6(z_6: Item):
    t_7: Owned = pure make(z_6, i_1)
    ask look(t_7) @hold#func_5 {
        seen(y_8) -> seen7(y_8)
    }
seen7(z_9: int):
    f_10: &Item = pure field.held[Owned](t_7)
    ask use(f_10) @hold#func_7 {
        used(y_11) -> used8(y_11)
    }
used8(z_12: int):
    t_13: int = pure addInt(z_9, z_12)
    ask drop_owned(t_7) @ℓ {
        reply() -> rel9()
    }
rel9():
    jump loop_2(t_4, t_13)
}

nest(int, Item) -> (Nest) {
start0(n_0: int, a_1: Item):
    ask make(n_0) @nest#func_1 {
        made(y_2) -> made1(y_2)
    }
made1(z_3: Item):
    t_4: Owned = pure make(a_1, n_0)
    t_5: Owned = pure make(z_3, 7)
    t_6: Nest = pure make(t_4, true, t_5)
    end ok(t_6)
}

inner(Nest) -> (int) {
start0(v_0: Nest):
    f_1: &Owned = pure field.last[Nest](v_0)
    ask look(f_1) @inner#func_2 {
        seen(y_2) -> seen1(y_2)
    }
seen1(z_3: int):
    f_4: &Owned = pure field.first[Nest](v_0)
    f_5: &Item = pure field.held[Owned](f_4)
    ask use(f_5) @inner#func_5 {
        used(y_6) -> used2(y_6)
    }
used2(z_7: int):
    f_8: int = pure field.plain[Owned](f_1)
    t_9: int = pure addInt(z_3, z_7)
    t_10: int = pure addInt(f_8, t_9)
    ask drop_nest(v_0) @ℓ {
        reply() -> rel3()
    }
rel3():
    end ok(t_10)
}

open(Nest) -> (Item) {
start0(v_0: Nest):
    case v_0 {
        fields(c_12, c_13, c_14) -> fields2(c_12, c_13, c_14)
    }
out1():
    jump out1()
fields2(z_1: Owned, z_2: bool, z_3: Owned):
    case z_1 {
        fields(c_10, c_11) -> fields4(c_10, c_11)
    }
out3():
    jump out3()
fields4(z_4: Item, z_5: int):
    case z_2 {
        false() -> false6()
        true() -> true8()
    }
out5():
    jump out5()
false6():
    ask drop_owned(z_3) @ℓ {
        reply() -> rel7()
    }
rel7():
    end ok(z_4)
true8():
    case z_3 {
        fields(c_8, c_9) -> fields10(c_8, c_9)
    }
out9():
    jump out9()
fields10(z_6: Item, z_7: int):
    ask release(z_4) @ℓ {
        reply() -> rel11()
    }
rel11():
    end ok(z_6)
}

reach(int) -> (int) {
start0(n_0: int):
    ask make(0) @reach#func_1 {
        made(y_1) -> made1(y_1)
    }
made1(z_2: Item):
    call nest(n_0, z_2) @reach#func_2 {
        ok(y_3) -> ok2(y_3)
    }
ok2(z_4: Nest):
    call inner(z_4) @reach#func_3 {
        ok(y_5) -> ok3(y_5)
    }
ok3(z_6: int):
    end ok(z_6)
}

deep(int) -> (Item??) {
start0(n_0: int):
    t_1: bool = pure eqInt(n_0, 0)
    case t_1 {
        true() -> true2()
        false() -> false3()
    }
out1(r_11: Item??):
    end ok(r_11)
true2():
    t_2: Item?? = pure make.None()
    jump out1(t_2)
false3():
    t_3: bool = pure eqInt(n_0, 1)
    case t_3 {
        true() -> true5()
        false() -> false6()
    }
out4(r_10: Item??):
    jump out1(r_10)
true5():
    t_4: Item? = pure make.None()
    t_5: Item?? = pure make.Some(t_4)
    jump out4(t_5)
false6():
    ask make(n_0) @deep#func_6 {
        made(y_6) -> made7(y_6)
    }
made7(z_7: Item):
    t_8: Item? = pure make.Some(z_7)
    t_9: Item?? = pure make.Some(t_8)
    jump out4(t_9)
}

depth(Item??) -> (int) {
start0(v_0: Item??):
    b_1: &Item?? = pure borrow(v_0)
    case b_1 {
        None() -> None2()
        Some(c_8) -> Some3(c_8)
    }
out1(r_9: int):
    ask drop_deep(v_0) @ℓ {
        reply() -> rel8()
    }
None2():
    jump out1(0)
Some3(z_2: &Item?):
    case z_2 {
        None() -> None5()
        Some(c_6) -> Some6(c_6)
    }
out4(r_7: int):
    jump out1(r_7)
None5():
    jump out4(1)
Some6(z_3: &Item):
    ask use(z_3) @depth#func_2 {
        used(y_4) -> used7(y_4)
    }
used7(z_5: int):
    jump out4(z_5)
rel8():
    end ok(r_9)
}

counts(int??) -> (int) {
start0(v_0: int??):
    case v_0 {
        None() -> None2()
        Some(c_4) -> Some3(c_4)
    }
out1():
    jump out1()
None2():
    end ok(-2)
Some3(z_1: int?):
    case z_1 {
        None() -> None5()
        Some(c_3) -> Some6(c_3)
    }
out4():
    jump out4()
None5():
    end ok(-1)
Some6(z_2: int):
    end ok(z_2)
}

generic(Pair[Item?, int]) -> (Pair[int, Item?]) {
start0(v_0: Pair[Item?, int]):
    case v_0 {
        fields(c_4, c_5) -> fields2(c_4, c_5)
    }
out1():
    jump out1()
fields2(z_1: Item?, z_2: int):
    t_3: Pair[int, Item?] = pure make(z_2, z_1)
    end ok(t_3)
}

move(int, Item) -> (int) {
start0(k_0: int, v_1: Item):
    t_2: Point = pure make(k_0, 1)
    old_3: Empty+Item = swap home(t_2, Full(v_1))
    b_4: &Empty+Item = pure borrow(old_3)
    case b_4 {
        Empty() -> Empty2()
        Full(c_9) -> Full3(c_9)
    }
out1(r_10: int):
    case old_3 {
        Empty() -> rel5()
        Full(o_12) -> rel6(o_12)
    }
Empty2():
    f_5: int = pure field.x[Point](t_2)
    jump out1(f_5)
Full3(z_6: &Item):
    ask use(z_6) @move#func_5 {
        used(y_7) -> used4(y_7)
    }
used4(z_8: int):
    jump out1(z_8)
rel5():
    end ok(r_10)
rel6(o_11: Item):
    ask release(o_11) @ℓ {
        reply() -> rel5()
    }
}

asked(int) -> (int) {
start0(n_0: int):
    ask locate(n_0) @asked#func_1 {
        at(y_1) -> at1(y_1)
        failed(y_4) -> failed2(y_4)
    }
at1(z_2: Point):
    f_3: int = pure field.y[Point](z_2)
    end ok(f_3)
failed2(z_5: Fault):
    end fault(z_5)
}

found(int) -> (Item?) {
start0(n_0: int):
    ask find(n_0) @found#func_1 {
        found(y_1) -> found2(y_1)
    }
out1():
    jump out1()
found2(z_2: Pair[Item?, int]):
    case z_2 {
        fields(c_5, c_6) -> fields3(c_5, c_6)
    }
fields3(z_3: Item?, z_4: int):
    end ok(z_3)
}
