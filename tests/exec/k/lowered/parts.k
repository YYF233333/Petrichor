type Option[T] = { None(), Some(T) }
type Item = class
type Pose = (at: Item, size: int, name: Item)
type Order = { Idle(), Give(Item, int), Both(Item, Item) }
type Side = enum { LEFT = 0, RIGHT = 5, EAST = 5 }
type Box = { Full(Pose), Lost(Side) }
request release(Item) take [0] releases { reply() }
request drop_pose(Pose) take [0] releases { reply() }
request drop_order(Order) take [0] releases { reply() }
request drop_box(Box) take [0] releases { reply() }
request make(int) { made(Item) }
request use(Item) borrow [0] yields { used(int) }
request look(Pose) borrow [0] yields { seen(int) }
request drop_maybe(Item?) take [0] releases { reply() }
contract build(int) -> (Pose) { ok }
contract read(Pose) -> (int) { ok }
contract apart(Pose) -> (int) { ok }
contract carry(Order) -> (int) { ok }
contract peek(Order) -> (int) { ok }
contract flip(Side) -> (Side) { ok }
contract boxed(Side) -> (int) { ok }
contract maybe(bool) -> (int) { ok }
block build made1 uses [k_0]
block build made2 uses [k_0, z_2]
block build seen3 uses [k_0, t_5]
block read used1 uses [p_0]
block read rel2 uses [t_5]
block apart used3 uses [z_1, z_2, z_3]
block apart rel4 uses [z_1, t_6]
block apart rel5 uses [t_6]
block carry used4 uses [z_1, z_2]
block carry rel5 uses [t_5]
block carry used7 uses [z_8, z_9]
block carry rel8 uses [z_8, z_11]
block carry rel9 uses [z_11]
block peek out1 uses [o_0]
block peek Idle2 uses [o_0]
block peek Give3 uses [o_0] borrows [z_2 of o_0]
block peek used4 uses [o_0, z_2, z_3]
block peek used5 uses [o_0, z_2, z_3, z_5]
block peek Both6 uses [o_0] borrows [z_11 of o_0, z_12 of o_0]
block peek used7 uses [o_0, z_11, z_12]
block peek rel8 uses [r_17]
block flip out1 uses [s_0]
block flip LEFT2 uses [s_0]
block flip RIGHT3 uses [s_0]
block boxed out1 uses [s_0, t_1]
block boxed Full2 uses [s_0, t_1] borrows [z_3 of t_1]
block boxed Lost3 uses [s_0, t_1]
block boxed out4 uses [s_0, t_1, z_6]
block boxed LEFT5 uses [s_0, t_1, z_6]
block boxed RIGHT6 uses [s_0, t_1, z_6]
block boxed rel7 uses [s_0, r_9]
block maybe out1 uses [b_0]
block maybe false2 uses [b_0]
block maybe true3 uses [b_0]
block maybe made4 uses [b_0]
block maybe out5 uses [b_0, r_5]
block maybe None6 uses [b_0, r_5]
block maybe Some7 uses [b_0, r_5] borrows [z_7 of r_5]
block maybe used8 uses [b_0, r_5, z_7]
block maybe rel9 uses [b_0, r_11]

build(int) -> (Pose) {
start0(k_0: int):
    ask make(1) @build#func_1 {
        made(y_1) -> made1(y_1)
    }
made1(z_2: Item):
    ask make(2) @build#func_2 {
        made(y_3) -> made2(y_3)
    }
made2(z_4: Item):
    t_5: Pose = pure make(z_4, k_0, z_2)
    ask look(t_5) @build#func_4 {
        seen(y_6) -> seen3(y_6)
    }
seen3(z_7: int):
    end ok(t_5)
}

read(Pose) -> (int) {
start0(p_0: Pose):
    f_1: &Item = pure field.name[Pose](p_0)
    ask use(f_1) @read#func_2 {
        used(y_2) -> used1(y_2)
    }
used1(z_3: int):
    f_4: int = pure field.size[Pose](p_0)
    t_5: int = pure addInt(z_3, f_4)
    ask drop_pose(p_0) @ℓ {
        reply() -> rel2()
    }
rel2():
    end ok(t_5)
}

apart(Pose) -> (int) {
start0(p_0: Pose):
    case p_0 {
        fields(c_7, c_8, c_9) -> fields2(c_7, c_8, c_9)
    }
out1():
    jump out1()
fields2(z_1: Item, z_2: int, z_3: Item):
    ask use(z_1) @apart#func_1 {
        used(y_4) -> used3(y_4)
    }
used3(z_5: int):
    t_6: int = pure addInt(z_5, z_2)
    ask release(z_3) @ℓ {
        reply() -> rel4()
    }
rel4():
    ask release(z_1) @ℓ {
        reply() -> rel5()
    }
rel5():
    end ok(t_6)
}

carry(Order) -> (int) {
start0(o_0: Order):
    case o_0 {
        Idle() -> Idle2()
        Give(c_6, c_7) -> Give3(c_6, c_7)
        Both(c_12, c_13) -> Both6(c_12, c_13)
    }
out1():
    jump out1()
Idle2():
    end ok(0)
Give3(z_1: Item, z_2: int):
    ask use(z_1) @carry#func_1 {
        used(y_3) -> used4(y_3)
    }
used4(z_4: int):
    t_5: int = pure addInt(z_4, z_2)
    ask release(z_1) @ℓ {
        reply() -> rel5()
    }
rel5():
    end ok(t_5)
Both6(z_8: Item, z_9: Item):
    ask use(z_9) @carry#func_3 {
        used(y_10) -> used7(y_10)
    }
used7(z_11: int):
    ask release(z_9) @ℓ {
        reply() -> rel8()
    }
rel8():
    ask release(z_8) @ℓ {
        reply() -> rel9()
    }
rel9():
    end ok(z_11)
}

peek(Order) -> (int) {
start0(o_0: Order):
    b_1: &Order = pure borrow(o_0)
    case b_1 {
        Idle() -> Idle2()
        Give(c_9, c_10) -> Give3(c_9, c_10)
        Both(c_15, c_16) -> Both6(c_15, c_16)
    }
out1(r_17: int):
    ask drop_order(o_0) @ℓ {
        reply() -> rel8()
    }
Idle2():
    jump out1(0)
Give3(z_2: &Item, z_3: int):
    ask use(z_2) @peek#func_2 {
        used(y_4) -> used4(y_4)
    }
used4(z_5: int):
    ask use(z_2) @peek#func_3 {
        used(y_6) -> used5(y_6)
    }
used5(z_7: int):
    t_8: int = pure addInt(z_5, z_7)
    jump out1(t_8)
Both6(z_11: &Item, z_12: &Item):
    ask use(z_12) @peek#func_5 {
        used(y_13) -> used7(y_13)
    }
used7(z_14: int):
    jump out1(z_14)
rel8():
    end ok(r_17)
}

flip(Side) -> (Side) {
start0(s_0: Side):
    case s_0 {
        LEFT() -> LEFT2()
        RIGHT() -> RIGHT3()
    }
out1(r_3: Side):
    end ok(r_3)
LEFT2():
    t_1: Side = pure make.RIGHT()
    jump out1(t_1)
RIGHT3():
    t_2: Side = pure make.LEFT()
    jump out1(t_2)
}

boxed(Side) -> (int) {
start0(s_0: Side):
    t_1: Box = pure make.Lost(s_0)
    b_2: &Box = pure borrow(t_1)
    case b_2 {
        Full(c_5) -> Full2(c_5)
        Lost(c_8) -> Lost3(c_8)
    }
out1(r_9: int):
    ask drop_box(t_1) @ℓ {
        reply() -> rel7()
    }
Full2(z_3: &Pose):
    f_4: int = pure field.size[Pose](z_3)
    jump out1(f_4)
Lost3(z_6: Side):
    case z_6 {
        LEFT() -> LEFT5()
        RIGHT() -> RIGHT6()
    }
out4(r_7: int):
    jump out1(r_7)
LEFT5():
    jump out4(1)
RIGHT6():
    jump out4(2)
rel7():
    end ok(r_9)
}

maybe(bool) -> (int) {
start0(b_0: bool):
    case b_0 {
        false() -> false2()
        true() -> true3()
    }
out1(r_5: Item?):
    b_6: &Item? = pure borrow(r_5)
    case b_6 {
        None() -> None6()
        Some(c_10) -> Some7(c_10)
    }
false2():
    t_1: Item? = pure make.None()
    jump out1(t_1)
true3():
    ask make(3) @maybe#func_2 {
        made(y_2) -> made4(y_2)
    }
made4(z_3: Item):
    t_4: Item? = pure make.Some(z_3)
    jump out1(t_4)
out5(r_11: int):
    ask drop_maybe(r_5) @ℓ {
        reply() -> rel9()
    }
None6():
    jump out5(0)
Some7(z_7: &Item):
    ask use(z_7) @maybe#func_5 {
        used(y_8) -> used8(y_8)
    }
used8(z_9: int):
    jump out5(z_9)
rel9():
    end ok(r_11)
}
