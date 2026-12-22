type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request find(int) { found(Empty+Node) }
request use(Node) borrow [0] { used(int) }
contract inloop(int) -> (int) { ok fault }
contract inbranch(bool) -> (int) { ok fault }
contract clear(bool) -> (int) { ok fault }
contract wrap(int) -> (int) { ok fault }
block inloop done_2 uses [k_0]
block inloop loop_3 uses [k_0]
block inloop rel4 uses [n_3]
block inloop rel5 uses [n_3]
block inloop false7 uses [k_0, t_4, i_5]
block inloop true8 uses [k_0, t_4, i_5]
block inloop false10 uses [k_0, t_4, i_5]
block inloop true11 uses [k_0, t_4, i_5]
block inloop found12 uses [k_0, t_4, i_5]
block inloop rel13 uses [k_0, i_5, z_12]
block inloop rel14 uses [k_0, i_5, z_12]
block inbranch made1 uses [b_0, t_1]
block inbranch out2 uses [b_0, z_3]
block inbranch after_3 uses [b_0, z_3]
block inbranch false5 uses [b_0, t_1, z_3]
block inbranch true6 uses [b_0, t_1, z_3]
block inbranch found7 uses [b_0, t_1, z_3]
block inbranch rel8 uses [b_0, z_3, z_6]
block inbranch rel9 uses [b_0, z_3, z_6]
block inbranch rel10 uses [b_0, r_9]
block inbranch rel11 uses [b_0]
block inbranch rel12 uses [b_0]
block inbranch failed13 uses [t_1]
block inbranch rel14 uses [z_13]
block inbranch rel15 uses [z_13]
block clear found1 uses [b_0]
block clear made2 uses [b_0, z_2]
block clear out3 uses [b_0, z_4]
block clear after_4 uses [b_0, z_4]
block clear false6 uses [b_0, z_2, z_4]
block clear true7 uses [b_0, z_2, z_4]
block clear rel8 uses [b_0, z_4, t_6]
block clear rel9 uses [b_0, z_4, t_6]
block clear rel10 uses [b_0, r_9]
block clear rel11 uses [b_0]
block clear rel12 uses [b_0]
block clear failed13 uses [z_2]
block clear rel14 uses [z_13]
block clear rel15 uses [z_13]
block wrap loop_2 uses [k_0]
block wrap false4 uses [k_0, t_2, i_3]
block wrap rel5 uses [i_3]
block wrap rel6 uses [i_3]
block wrap true7 uses [k_0, t_2, i_3]
block wrap made8 uses [k_0, t_2, i_3]
block wrap used9 uses [k_0, t_2, i_3, z_8]
block wrap rel10 uses [k_0, i_3, t_11]
block wrap rel11 uses [k_0, i_3, t_11]
block wrap failed12 uses [t_2]
block wrap rel13 uses [z_16]
block wrap rel14 uses [z_16]

inloop(int) -> (int) {
start0(k_0: int):
    t_1: Empty+Node = pure Empty()
    jump loop_3(t_1, 0)
out1():
    jump out1()
done_2(t_2: Empty+Node, n_3: int):
    case t_2 {
        Empty() -> rel4()
        Full(o_7) -> rel5(o_7)
    }
loop_3(t_4: Empty+Node, i_5: int):
    t_8: bool = pure ltInt(i_5, k_0)
    case t_8 {
        false() -> false7()
        true() -> true8()
    }
rel4():
    end ok(n_3)
rel5(o_6: Node):
    ask release(o_6) @ℓ {
        reply() -> rel4()
    }
out6():
    jump out6()
false7():
    jump done_2(t_4, i_5)
true8():
    t_9: bool = pure ltInt(0, i_5)
    case t_9 {
        false() -> false10()
        true() -> true11()
    }
out9():
    jump out9()
false10():
    t_10: int = pure addInt(i_5, 1)
    jump loop_3(t_4, t_10)
true11():
    ask find(i_5) @inloop#func_5 {
        found(y_11) -> found12(y_11)
    }
found12(z_12: Empty+Node):
    case t_4 {
        Empty() -> rel13()
        Full(o_15) -> rel14(o_15)
    }
rel13():
    t_13: int = pure addInt(i_5, 1)
    jump loop_3(z_12, t_13)
rel14(o_14: Node):
    ask release(o_14) @ℓ {
        reply() -> rel13()
    }
}

inbranch(bool) -> (int) {
start0(b_0: bool):
    t_1: Empty+Node = pure Empty()
    ask make(1) @inbranch#func_2 {
        made(y_2) -> made1(y_2)
        failed(y_12) -> failed13(y_12)
    }
made1(z_3: Node):
    case b_0 {
        false() -> false5()
        true() -> true6()
    }
out2(r_9: Empty+Node):
    ask release(z_3) @ℓ {
        reply() -> rel10()
    }
after_3(t_4: Empty+Node):
    jump out2(t_4)
out4():
    jump out4()
false5():
    jump after_3(t_1)
true6():
    ask find(2) @inbranch#func_3 {
        found(y_5) -> found7(y_5)
    }
found7(z_6: Empty+Node):
    case t_1 {
        Empty() -> rel8()
        Full(o_8) -> rel9(o_8)
    }
rel8():
    jump after_3(z_6)
rel9(o_7: Node):
    ask release(o_7) @ℓ {
        reply() -> rel8()
    }
rel10():
    case r_9 {
        Empty() -> rel11()
        Full(o_11) -> rel12(o_11)
    }
rel11():
    end ok(7)
rel12(o_10: Node):
    ask release(o_10) @ℓ {
        reply() -> rel11()
    }
failed13(z_13: Fault):
    case t_1 {
        Empty() -> rel14()
        Full(o_15) -> rel15(o_15)
    }
rel14():
    end fault(z_13)
rel15(o_14: Node):
    ask release(o_14) @ℓ {
        reply() -> rel14()
    }
}

clear(bool) -> (int) {
start0(b_0: bool):
    ask find(1) @clear#func_1 {
        found(y_1) -> found1(y_1)
    }
found1(z_2: Empty+Node):
    ask make(2) @clear#func_2 {
        made(y_3) -> made2(y_3)
        failed(y_12) -> failed13(y_12)
    }
made2(z_4: Node):
    case b_0 {
        false() -> false6()
        true() -> true7()
    }
out3(r_9: Empty+Node):
    ask release(z_4) @ℓ {
        reply() -> rel10()
    }
after_4(a_5: Empty+Node):
    jump out3(a_5)
out5():
    jump out5()
false6():
    jump after_4(z_2)
true7():
    t_6: Empty+Node = pure Empty()
    case z_2 {
        Empty() -> rel8()
        Full(o_8) -> rel9(o_8)
    }
rel8():
    jump after_4(t_6)
rel9(o_7: Node):
    ask release(o_7) @ℓ {
        reply() -> rel8()
    }
rel10():
    case r_9 {
        Empty() -> rel11()
        Full(o_11) -> rel12(o_11)
    }
rel11():
    end ok(7)
rel12(o_10: Node):
    ask release(o_10) @ℓ {
        reply() -> rel11()
    }
failed13(z_13: Fault):
    case z_2 {
        Empty() -> rel14()
        Full(o_15) -> rel15(o_15)
    }
rel14():
    end fault(z_13)
rel15(o_14: Node):
    ask release(o_14) @ℓ {
        reply() -> rel14()
    }
}

wrap(int) -> (int) {
start0(k_0: int):
    t_1: Empty+Node = pure Empty()
    jump loop_2(t_1, 0)
out1():
    jump out1()
loop_2(t_2: Empty+Node, i_3: int):
    t_4: bool = pure ltInt(i_3, k_0)
    case t_4 {
        false() -> false4()
        true() -> true7()
    }
out3():
    jump out3()
false4():
    case t_2 {
        Empty() -> rel5()
        Full(o_6) -> rel6(o_6)
    }
rel5():
    end ok(i_3)
rel6(o_5: Node):
    ask release(o_5) @ℓ {
        reply() -> rel5()
    }
true7():
    ask make(i_3) @wrap#func_3 {
        made(y_7) -> made8(y_7)
        failed(y_15) -> failed12(y_15)
    }
made8(z_8: Node):
    ask use(z_8) @wrap#func_4 {
        used(y_9) -> used9(y_9)
    }
used9(z_10: int):
    t_11: Empty+Node = pure Full(z_8)
    case t_2 {
        Empty() -> rel10()
        Full(o_14) -> rel11(o_14)
    }
rel10():
    t_12: int = pure addInt(i_3, 1)
    jump loop_2(t_11, t_12)
rel11(o_13: Node):
    ask release(o_13) @ℓ {
        reply() -> rel10()
    }
failed12(z_16: Fault):
    case t_2 {
        Empty() -> rel13()
        Full(o_18) -> rel14(o_18)
    }
rel13():
    end fault(z_16)
rel14(o_17: Node):
    ask release(o_17) @ℓ {
        reply() -> rel13()
    }
}
