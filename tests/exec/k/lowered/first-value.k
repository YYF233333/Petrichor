type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) }
contract looped(int) -> (int) { ok fault }
contract branched(bool) -> (int) { ok fault }
block looped made1 uses [k_0, t_1]
block looped out2 uses [k_0, z_3]
block looped loop_3 uses [k_0, z_3]
block looped out4 uses [k_0, z_3, x_4, i_5]
block looped false5 uses [k_0, z_3, x_4, i_5]
block looped true6 uses [k_0, z_3, x_4, i_5]
block looped made7 uses [k_0, z_3, x_4, i_5]
block looped rel8 uses [k_0, z_3, i_5, z_8]
block looped used9 uses [k_0, z_3, i_5, z_8]
block looped rel10 uses [k_0, z_3, i_5, z_8]
block looped failed11 uses [x_4, z_3]
block looped rel12 uses [x_4, z_16]
block looped rel13 uses [z_16]
block looped rel14 uses [z_16]
block looped rel15 uses [k_0, h_21, r_20]
block looped rel16 uses [k_0, r_20]
block looped rel17 uses [k_0, r_20]
block looped failed18 uses [t_1]
block looped rel19 uses [z_25]
block looped rel20 uses [z_25]
block branched made1 uses [b_0, t_1]
block branched after_3 uses [b_0, z_3]
block branched Empty5 uses [b_0, z_3]
block branched Full7 uses [b_0, z_3]
block branched used8 uses [b_0, z_3, z_5]
block branched rel9 uses [z_5, z_7]
block branched rel10 uses [z_7]
block branched false12 uses [b_0, t_1, z_3]
block branched true13 uses [b_0, t_1, z_3]
block branched made14 uses [b_0, t_1, z_3]
block branched rel15 uses [b_0, z_3, z_10]
block branched rel16 uses [b_0, z_3, z_10]
block branched failed17 uses [t_1, z_3]
block branched rel18 uses [t_1, z_15]
block branched rel19 uses [z_15]
block branched rel20 uses [z_15]
block branched failed21 uses [t_1]
block branched rel22 uses [z_19]
block branched rel23 uses [z_19]

looped(int) -> (int) {
start0(k_0: int):
    t_1: Empty+Node = pure Empty()
    ask make(100) @looped#func_2 {
        made(y_2) -> made1(y_2)
        failed(y_24) -> failed18(y_24)
    }
made1(z_3: Node):
    jump loop_3(t_1, 0)
out2(r_20: int, h_21: Empty+Node):
    ask release(z_3) @ℓ {
        reply() -> rel15()
    }
loop_3(x_4: Empty+Node, i_5: int):
    t_6: bool = pure ltInt(i_5, k_0)
    case t_6 {
        false() -> false5()
        true() -> true6()
    }
out4(r_19: int):
    jump out2(r_19, x_4)
false5():
    jump out4(i_5)
true6():
    ask make(i_5) @looped#func_4 {
        made(y_7) -> made7(y_7)
        failed(y_15) -> failed11(y_15)
    }
made7(z_8: Node):
    case x_4 {
        Empty() -> rel8()
        Full(o_14) -> rel10(o_14)
    }
rel8():
    ask use(z_8) @looped#func_5 {
        used(y_9) -> used9(y_9)
    }
used9(z_10: int):
    t_11: Empty+Node = pure Full(z_8)
    t_12: int = pure addInt(i_5, 1)
    jump loop_3(t_11, t_12)
rel10(o_13: Node):
    ask release(o_13) @ℓ {
        reply() -> rel8()
    }
failed11(z_16: Fault):
    ask release(z_3) @ℓ {
        reply() -> rel12()
    }
rel12():
    case x_4 {
        Empty() -> rel13()
        Full(o_18) -> rel14(o_18)
    }
rel13():
    end fault(z_16)
rel14(o_17: Node):
    ask release(o_17) @ℓ {
        reply() -> rel13()
    }
rel15():
    case h_21 {
        Empty() -> rel16()
        Full(o_23) -> rel17(o_23)
    }
rel16():
    end ok(r_20)
rel17(o_22: Node):
    ask release(o_22) @ℓ {
        reply() -> rel16()
    }
failed18(z_25: Fault):
    case t_1 {
        Empty() -> rel19()
        Full(o_27) -> rel20(o_27)
    }
rel19():
    end fault(z_25)
rel20(o_26: Node):
    ask release(o_26) @ℓ {
        reply() -> rel19()
    }
}

branched(bool) -> (int) {
start0(b_0: bool):
    t_1: Empty+Node = pure Empty()
    ask make(1) @branched#func_2 {
        made(y_2) -> made1(y_2)
        failed(y_18) -> failed21(y_18)
    }
made1(z_3: Node):
    case b_0 {
        false() -> false12()
        true() -> true13()
    }
out2():
    jump out2()
after_3(x_4: Empty+Node):
    case x_4 {
        Empty() -> Empty5()
        Full(c_8) -> Full7(c_8)
    }
out4():
    jump out4()
Empty5():
    ask release(z_3) @ℓ {
        reply() -> rel6()
    }
rel6():
    end ok(0)
Full7(z_5: Node):
    ask use(z_5) @branched#func_4 {
        used(y_6) -> used8(y_6)
    }
used8(z_7: int):
    ask release(z_3) @ℓ {
        reply() -> rel9()
    }
rel9():
    ask release(z_5) @ℓ {
        reply() -> rel10()
    }
rel10():
    end ok(z_7)
out11():
    jump out11()
false12():
    jump after_3(t_1)
true13():
    ask make(2) @branched#func_3 {
        made(y_9) -> made14(y_9)
        failed(y_14) -> failed17(y_14)
    }
made14(z_10: Node):
    case t_1 {
        Empty() -> rel15()
        Full(o_13) -> rel16(o_13)
    }
rel15():
    t_11: Empty+Node = pure Full(z_10)
    jump after_3(t_11)
rel16(o_12: Node):
    ask release(o_12) @ℓ {
        reply() -> rel15()
    }
failed17(z_15: Fault):
    ask release(z_3) @ℓ {
        reply() -> rel18()
    }
rel18():
    case t_1 {
        Empty() -> rel19()
        Full(o_17) -> rel20(o_17)
    }
rel19():
    end fault(z_15)
rel20(o_16: Node):
    ask release(o_16) @ℓ {
        reply() -> rel19()
    }
failed21(z_19: Fault):
    case t_1 {
        Empty() -> rel22()
        Full(o_21) -> rel23(o_21)
    }
rel22():
    end fault(z_19)
rel23(o_20: Node):
    ask release(o_20) @ℓ {
        reply() -> rel22()
    }
}
