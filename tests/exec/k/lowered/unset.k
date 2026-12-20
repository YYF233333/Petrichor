type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
request find(int) { found(Empty+Node) give [0] }
contract inloop(int) -> (int) { ok fault }
contract inbranch(bool) -> (int) { ok fault }
contract clear(bool) -> (int) { ok fault }
block inloop done_2 uses [k_0] holds [t_2]
block inloop loop_3 uses [k_0] holds [t_4]
block inloop rel4 uses [n_3]
block inloop rel5 uses [n_3] holds [o_6]
block inloop false7 uses [k_0, t_4, i_5] holds [t_4]
block inloop true8 uses [k_0, t_4, i_5] holds [t_4]
block inloop false10 uses [k_0, t_4, i_5] holds [t_4]
block inloop true11 uses [k_0, t_4, i_5] holds [t_4]
block inloop found12 uses [k_0, t_4, i_5] holds [t_4, z_12]
block inloop rel13 uses [k_0, i_5, z_12, t_4] holds [z_12]
block inloop rel14 uses [k_0, i_5, z_12, t_4] holds [z_12, o_14]
block inbranch made1 uses [b_0, u_1] holds [u_1, z_3]
block inbranch out2 uses [b_0, z_3] holds [r_9, z_3]
block inbranch after_3 uses [b_0, z_3] holds [t_4, z_3]
block inbranch false5 uses [b_0, u_1, z_3] holds [u_1, z_3]
block inbranch true6 uses [b_0, u_1, z_3] holds [u_1, z_3]
block inbranch found7 uses [b_0, u_1, z_3] holds [u_1, z_3, z_6]
block inbranch rel8 uses [b_0, z_3, z_6, u_1] holds [z_6, z_3]
block inbranch rel9 uses [b_0, z_3, z_6, u_1] holds [z_6, z_3, o_7]
block inbranch rel10 uses [b_0, z_3, r_9] holds [r_9]
block inbranch rel11 uses [b_0, z_3, r_9]
block inbranch rel12 uses [b_0, z_3, r_9] holds [o_10]
block inbranch failed13 uses [u_1] holds [u_1]
block inbranch rel14 uses [z_13]
block inbranch rel15 uses [z_13] holds [o_14]
block clear found1 uses [b_0] holds [z_2]
block clear made2 uses [b_0, z_2] holds [z_2, z_4]
block clear out3 uses [b_0, z_4] holds [r_9, z_4]
block clear after_4 uses [b_0, z_4] holds [a_5, z_4]
block clear false6 uses [b_0, z_2, z_4] holds [z_2, z_4]
block clear true7 uses [b_0, z_2, z_4] holds [z_2, z_4]
block clear rel8 uses [b_0, z_4, u_6, z_2] holds [u_6, z_4]
block clear rel9 uses [b_0, z_4, u_6, z_2] holds [u_6, z_4, o_7]
block clear rel10 uses [b_0, z_4, r_9] holds [r_9]
block clear rel11 uses [b_0, z_4, r_9]
block clear rel12 uses [b_0, z_4, r_9] holds [o_10]
block clear failed13 uses [z_2] holds [z_2]
block clear rel14 uses [z_13]
block clear rel15 uses [z_13] holds [o_14]

inloop(int) -> (int) {
start0(k_0: int):
    u_1: Empty+Node = hold Empty
    jump loop_3(u_1, 0)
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
    ask find(i_5) @L6_1_5 {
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
    u_1: Empty+Node = hold Empty
    ask make(1) @L2_1_9 {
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
    jump after_3(u_1)
true6():
    ask find(2) @L4_1_5 {
        found(y_5) -> found7(y_5)
    }
found7(z_6: Empty+Node):
    case u_1 {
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
    case u_1 {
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
    ask find(1) @L1_1_9 {
        found(y_1) -> found1(y_1)
    }
found1(z_2: Empty+Node):
    ask make(2) @L2_1_9 {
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
    u_6: Empty+Node = hold Empty
    case z_2 {
        Empty() -> rel8()
        Full(o_8) -> rel9(o_8)
    }
rel8():
    jump after_4(u_6)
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
