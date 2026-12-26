type Option[T] = { None(), Some(T) }
type Item = class
type Result[R, E] = { Ok(R), Err(E) }
type Way = enum { UP = 1, DOWN = 2, LEFT = 3, RIGHT = 4, NORTH = 1 }
type Flag = enum { A = 1, B = 16, C = 256, D = 65536 }
type Sign = enum { MINUS = -1, PLUS = 1 }
type Back = enum { ON = 1, OFF = 0 }
type Only = enum { ONE = 7 }
type Wide = enum { LOW = -9223372036854775808, MID = 0, HIGH = 9223372036854775807 }
type Point = (x: int, y: int)
type Order = { Idle(), Move(to: Point, way: Way), Give(what: Item), Swap(Item, Item?, bool) }
type Plan = (first: Order, tries: int, then: Order?)
type Cell = { Just(Plan) }
storage seen(Order): int
storage noted(int?): int
request release(Item) take [0] releases { reply() }
request drop_maybe(Item?) take [0] releases { reply() }
request drop_order(Order) take [0] releases { reply() }
request drop_later(Order?) take [0] releases { reply() }
request drop_plan(Plan) take [0] releases { reply() }
request drop_cell(Cell) take [0] releases { reply() }
request drop_result(Result[Order, int]) take [0] releases { reply() }
request use(Item) borrow [0] yields { used(int) }
request look(Order) borrow [0] yields { seen(int) }
request next(int) yields { order(Result[Order, int]) }
contract turn(Way) -> (Way) { ok }
contract bits(Flag) -> (int) { ok }
contract sign(Sign) -> (Back) { ok }
contract back(Back) -> (Sign) { ok }
contract only(Only) -> (int) { ok }
contract wide(Wide) -> (Wide) { ok }
contract step(Order) -> (int) { ok }
contract peek(Order) -> (int) { ok }
contract plan(Order, Item) -> (Cell) { ok }
contract run(Cell) -> (int) { ok }
contract follow(int) -> (int) { ok }
contract spin(int, Order) -> (Order, Way) { ok }
contract mark(int, int?) -> (int) { ok }
contract tell(Result[Order, int]) -> (Order?) { ok }
block turn out1 uses [w_0]
block turn UP2 uses [w_0]
block turn DOWN3 uses [w_0]
block turn LEFT4 uses [w_0]
block turn RIGHT5 uses [w_0]
block bits out1 uses [f_0]
block bits A2 uses [f_0]
block bits B3 uses [f_0]
block bits C4 uses [f_0]
block bits D5 uses [f_0]
block sign out1 uses [s_0]
block sign MINUS2 uses [s_0]
block sign PLUS3 uses [s_0]
block back out1 uses [b_0]
block back ON2 uses [b_0]
block back OFF3 uses [b_0]
block only out1 uses [o_0]
block only ONE2 uses [o_0]
block wide out1 uses [w_0]
block wide LOW2 uses [w_0]
block wide MID3 uses [w_0]
block wide HIGH4 uses [w_0]
block step out4 uses [z_1, z_2, f_3]
block step UP5 uses [z_1, z_2, f_3]
block step DOWN6 uses [z_1, z_2, f_3]
block step LEFT7 uses [z_1, z_2, f_3]
block step RIGHT8 uses [z_1, z_2, f_3]
block step used10 uses [z_8]
block step rel11 uses [z_10]
block step None14 uses [z_12, z_14]
block step used15 uses [z_12, z_14]
block step rel16 uses [z_16]
block step Some17 uses [z_12, z_14]
block step true19 uses [z_12, z_14, z_17]
block step used20 uses [z_12, z_14, z_17]
block step rel21 uses [z_12, z_19]
block step rel22 uses [z_19]
block step false23 uses [z_12, z_14, z_17]
block step rel24 uses [z_12]
block peek out1 uses [o_0]
block peek Idle2 uses [o_0]
block peek Move3 uses [o_0]
block peek Give4 uses [o_0] borrows [z_7 of o_0]
block peek used5 uses [o_0, z_7]
block peek Swap6 uses [o_0] borrows [z_11 of o_0, z_12 of o_0]
block peek out7 uses [o_0, z_11, z_12, z_13]
block peek None8 uses [o_0, z_11, z_12, z_13]
block peek used9 uses [o_0, z_11, z_12, z_13]
block peek Some10 uses [o_0, z_11, z_12, z_13] borrows [z_16 of o_0]
block peek used11 uses [o_0, z_11, z_12, z_13, z_16]
block peek used12 uses [o_0, z_11, z_12, z_13, z_16, z_18]
block peek rel13 uses [r_27]
block run seen5 uses [z_2, z_3, z_4]
block run None7 uses [z_2, z_3, z_6]
block run rel8 uses [t_7]
block run Some9 uses [z_2, z_3, z_6]
block run ok10 uses [z_2, z_3, z_6]
block run rel11 uses [t_11]
block follow loop_2 uses [n_0]
block follow false4 uses [n_0, i_1, acc_2]
block follow true5 uses [n_0, i_1, acc_2]
block follow out6 uses [n_0, i_1, acc_2, t_4]
block follow order7 uses [n_0, i_1, acc_2, t_4]
block follow Ok8 uses [n_0, i_1, acc_2, t_4]
block follow ok9 uses [n_0, i_1, acc_2, t_4]
block follow Err10 uses [n_0, i_1, acc_2, t_4]
block spin loop_2 uses [n_0, o_1]
block spin false4 uses [n_0, o_1, i_2, at_3, w_4]
block spin rel5 uses [t_6, w_4]
block spin true6 uses [n_0, o_1, i_2, at_3, w_4]
block spin ok7 uses [n_0, o_1, i_2, at_3, w_4, t_8]
block spin Idle9 uses [n_0, o_1, i_2, at_3, w_4]
block spin rel10 uses [t_12, w_4]
block spin Move11 uses [n_0, o_1, i_2, at_3, w_4]
block spin Give12 uses [n_0, o_1, i_2, at_3, w_4]
block spin rel13 uses [t_19, w_4]
block spin Swap14 uses [n_0, o_1, i_2, at_3, w_4]
block spin rel15 uses [t_24, w_4]
block mark out1 uses [k_0, v_1, old_2]
block mark None2 uses [k_0, v_1, old_2]
block mark Some3 uses [k_0, v_1, old_2]
block mark out4 uses [k_0, v_1, old_2, r_7, old_8]
block mark Empty5 uses [k_0, v_1, old_2, r_7, old_8]
block mark Full6 uses [k_0, v_1, old_2, r_7, old_8]

turn(Way) -> (Way) {
start0(w_0: Way):
    case w_0 {
        UP() -> UP2()
        DOWN() -> DOWN3()
        LEFT() -> LEFT4()
        RIGHT() -> RIGHT5()
    }
out1(r_5: Way):
    end ok(r_5)
UP2():
    t_1: Way = pure make.RIGHT()
    jump out1(t_1)
DOWN3():
    t_2: Way = pure make.LEFT()
    jump out1(t_2)
LEFT4():
    t_3: Way = pure make.UP()
    jump out1(t_3)
RIGHT5():
    t_4: Way = pure make.DOWN()
    jump out1(t_4)
}

bits(Flag) -> (int) {
start0(f_0: Flag):
    case f_0 {
        A() -> A2()
        B() -> B3()
        C() -> C4()
        D() -> D5()
    }
out1(r_1: int):
    end ok(r_1)
A2():
    jump out1(1)
B3():
    jump out1(2)
C4():
    jump out1(3)
D5():
    jump out1(4)
}

sign(Sign) -> (Back) {
start0(s_0: Sign):
    case s_0 {
        MINUS() -> MINUS2()
        PLUS() -> PLUS3()
    }
out1(r_3: Back):
    end ok(r_3)
MINUS2():
    t_1: Back = pure make.OFF()
    jump out1(t_1)
PLUS3():
    t_2: Back = pure make.ON()
    jump out1(t_2)
}

back(Back) -> (Sign) {
start0(b_0: Back):
    case b_0 {
        ON() -> ON2()
        OFF() -> OFF3()
    }
out1(r_3: Sign):
    end ok(r_3)
ON2():
    t_1: Sign = pure make.PLUS()
    jump out1(t_1)
OFF3():
    t_2: Sign = pure make.MINUS()
    jump out1(t_2)
}

only(Only) -> (int) {
start0(o_0: Only):
    case o_0 {
        ONE() -> ONE2()
    }
out1(r_1: int):
    end ok(r_1)
ONE2():
    jump out1(1)
}

wide(Wide) -> (Wide) {
start0(w_0: Wide):
    case w_0 {
        LOW() -> LOW2()
        MID() -> MID3()
        HIGH() -> HIGH4()
    }
out1(r_4: Wide):
    end ok(r_4)
LOW2():
    t_1: Wide = pure make.MID()
    jump out1(t_1)
MID3():
    t_2: Wide = pure make.HIGH()
    jump out1(t_2)
HIGH4():
    t_3: Wide = pure make.LOW()
    jump out1(t_3)
}

step(Order) -> (int) {
start0(o_0: Order):
    case o_0 {
        Idle() -> Idle2()
        Move(c_6, c_7) -> Move3(c_6, c_7)
        Give(c_11) -> Give9(c_11)
        Swap(c_21, c_22, c_23) -> Swap12(c_21, c_22, c_23)
    }
out1():
    jump out1()
Idle2():
    end ok(0)
Move3(z_1: Point, z_2: Way):
    f_3: int = pure field.x[Point](z_1)
    case z_2 {
        UP() -> UP5()
        DOWN() -> DOWN6()
        LEFT() -> LEFT7()
        RIGHT() -> RIGHT8()
    }
out4(r_4: int):
    t_5: int = pure addInt(f_3, r_4)
    end ok(t_5)
UP5():
    jump out4(10)
DOWN6():
    jump out4(20)
LEFT7():
    jump out4(30)
RIGHT8():
    jump out4(40)
Give9(z_8: Item):
    ask use(z_8) @step#func_3 {
        used(y_9) -> used10(y_9)
    }
used10(z_10: int):
    ask release(z_8) @ℓ {
        reply() -> rel11()
    }
rel11():
    end ok(z_10)
Swap12(z_12: Item, z_13: Item?, z_14: bool):
    case z_13 {
        None() -> None14()
        Some(c_20) -> Some17(c_20)
    }
out13():
    jump out13()
None14():
    ask use(z_12) @step#func_4 {
        used(y_15) -> used15(y_15)
    }
used15(z_16: int):
    ask release(z_12) @ℓ {
        reply() -> rel16()
    }
rel16():
    end ok(z_16)
Some17(z_17: Item):
    case z_14 {
        true() -> true19()
        false() -> false23()
    }
out18():
    jump out18()
true19():
    ask use(z_17) @step#func_5 {
        used(y_18) -> used20(y_18)
    }
used20(z_19: int):
    ask release(z_17) @ℓ {
        reply() -> rel21()
    }
rel21():
    ask release(z_12) @ℓ {
        reply() -> rel22()
    }
rel22():
    end ok(z_19)
false23():
    ask release(z_17) @ℓ {
        reply() -> rel24()
    }
rel24():
    ask release(z_12) @ℓ {
        reply() -> rel25()
    }
rel25():
    end ok(-1)
}

peek(Order) -> (int) {
start0(o_0: Order):
    b_1: &Order = pure borrow(o_0)
    case b_1 {
        Idle() -> Idle2()
        Move(c_5, c_6) -> Move3(c_5, c_6)
        Give(c_10) -> Give4(c_10)
        Swap(c_24, c_25, c_26) -> Swap6(c_24, c_25, c_26)
    }
out1(r_27: int):
    ask drop_order(o_0) @ℓ {
        reply() -> rel13()
    }
Idle2():
    jump out1(0)
Move3(z_2: Point, z_3: Way):
    f_4: int = pure field.y[Point](z_2)
    jump out1(f_4)
Give4(z_7: &Item):
    ask use(z_7) @peek#func_3 {
        used(y_8) -> used5(y_8)
    }
used5(z_9: int):
    jump out1(z_9)
Swap6(z_11: &Item, z_12: &Item?, z_13: bool):
    case z_12 {
        None() -> None8()
        Some(c_22) -> Some10(c_22)
    }
out7(r_23: int):
    jump out1(r_23)
None8():
    ask use(z_11) @peek#func_4 {
        used(y_14) -> used9(y_14)
    }
used9(z_15: int):
    jump out7(z_15)
Some10(z_16: &Item):
    ask use(z_16) @peek#func_5 {
        used(y_17) -> used11(y_17)
    }
used11(z_18: int):
    ask use(z_11) @peek#func_6 {
        used(y_19) -> used12(y_19)
    }
used12(z_20: int):
    t_21: int = pure addInt(z_18, z_20)
    jump out7(t_21)
rel13():
    end ok(r_27)
}

plan(Order, Item) -> (Cell) {
start0(o_0: Order, a_1: Item):
    t_2: Order = pure make.Give(a_1)
    t_3: Order? = pure make.Some(t_2)
    t_4: Plan = pure make(o_0, 3, t_3)
    t_5: Cell = pure make.Just(t_4)
    end ok(t_5)
}

run(Cell) -> (int) {
start0(c_0: Cell):
    case c_0 {
        Just(c_16) -> Just2(c_16)
    }
out1():
    jump out1()
Just2(z_1: Plan):
    case z_1 {
        fields(c_13, c_14, c_15) -> fields4(c_13, c_14, c_15)
    }
out3():
    jump out3()
fields4(z_2: Order, z_3: int, z_4: Order?):
    ask look(z_2) @run#func_1 {
        seen(y_5) -> seen5(y_5)
    }
seen5(z_6: int):
    case z_4 {
        None() -> None7()
        Some(c_12) -> Some9(c_12)
    }
out6():
    jump out6()
None7():
    t_7: int = pure addInt(z_6, z_3)
    ask drop_order(z_2) @ℓ {
        reply() -> rel8()
    }
rel8():
    end ok(t_7)
Some9(z_8: Order):
    call step(z_8) @run#func_3 {
        ok(y_9) -> ok10(y_9)
    }
ok10(z_10: int):
    t_11: int = pure addInt(z_6, z_10)
    ask drop_order(z_2) @ℓ {
        reply() -> rel11()
    }
rel11():
    end ok(t_11)
}

follow(int) -> (int) {
start0(n_0: int):
    jump loop_2(0, 1)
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
    ask next(i_1) @follow#func_3 {
        order(y_5) -> order7(y_5)
    }
out6(r_15: int):
    jump loop_2(t_4, r_15)
order7(z_6: Result[Order, int]):
    case z_6 {
        Ok(c_11) -> Ok8(c_11)
        Err(c_14) -> Err10(c_14)
    }
Ok8(z_7: Order):
    call step(z_7) @follow#func_4 {
        ok(y_8) -> ok9(y_8)
    }
ok9(z_9: int):
    t_10: int = pure addInt(acc_2, z_9)
    jump out6(t_10)
Err10(z_12: int):
    t_13: int = pure mulInt(acc_2, z_12)
    jump out6(t_13)
}

spin(int, Order) -> (Order, Way) {
start0(n_0: int, o_1: Order):
    t_28: Point = pure make(1, 2)
    t_29: Way = pure make.UP()
    jump loop_2(0, t_28, t_29)
out1():
    jump out1()
loop_2(i_2: int, at_3: Point, w_4: Way):
    t_5: bool = pure ltInt(i_2, n_0)
    case t_5 {
        false() -> false4()
        true() -> true6()
    }
out3():
    jump out3()
false4():
    t_6: Order = pure make.Move(at_3, w_4)
    ask drop_order(o_1) @ℓ {
        reply() -> rel5()
    }
rel5():
    end ok(t_6, w_4)
true6():
    f_7: int = pure field.y[Point](at_3)
    t_8: Point = pure make(f_7, i_2)
    call turn(w_4) @spin#func_5 {
        ok(y_9) -> ok7(y_9)
    }
ok7(z_10: Way):
    t_11: Order = pure make.Move(t_8, z_10)
    case t_11 {
        Idle() -> Idle9()
        Move(c_16, c_17) -> Move11(c_16, c_17)
        Give(c_20) -> Give12(c_20)
        Swap(c_25, c_26, c_27) -> Swap14(c_25, c_26, c_27)
    }
out8():
    jump out8()
Idle9():
    t_12: Order = pure make.Idle()
    ask drop_order(o_1) @ℓ {
        reply() -> rel10()
    }
rel10():
    end ok(t_12, w_4)
Move11(z_13: Point, z_14: Way):
    t_15: int = pure addInt(i_2, 1)
    jump loop_2(t_15, z_13, z_14)
Give12(z_18: Item):
    t_19: Order = pure make.Give(z_18)
    ask drop_order(o_1) @ℓ {
        reply() -> rel13()
    }
rel13():
    end ok(t_19, w_4)
Swap14(z_21: Item, z_22: Item?, z_23: bool):
    t_24: Order = pure make.Swap(z_21, z_22, z_23)
    ask drop_order(o_1) @ℓ {
        reply() -> rel15()
    }
rel15():
    end ok(t_24, w_4)
}

mark(int, int?) -> (int) {
start0(k_0: int, v_1: int?):
    old_2: Empty+int = swap noted(v_1, Full(k_0))
    case v_1 {
        None() -> None2()
        Some(c_6) -> Some3(c_6)
    }
out1(r_7: int?):
    old_8: Empty+int = swap noted(r_7, Full(5))
    case old_8 {
        Empty() -> Empty5()
        Full(c_10) -> Full6(c_10)
    }
None2():
    t_3: int? = pure make.None()
    jump out1(t_3)
Some3(z_4: int):
    t_5: int? = pure make.Some(z_4)
    jump out1(t_5)
out4(r_11: int):
    end ok(r_11)
Empty5():
    jump out4(-1)
Full6(z_9: int):
    jump out4(z_9)
}

tell(Result[Order, int]) -> (Order?) {
start0(r_0: Result[Order, int]):
    case r_0 {
        Ok(c_3) -> Ok2(c_3)
        Err(c_6) -> Err3(c_6)
    }
out1():
    jump out1()
Ok2(z_1: Order):
    t_2: Order? = pure make.Some(z_1)
    end ok(t_2)
Err3(z_4: int):
    t_5: Order? = pure make.None()
    end ok(t_5)
}
