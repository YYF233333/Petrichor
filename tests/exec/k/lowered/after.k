type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
request use(Node) { used(int) }
contract after(int) -> (int) { ok fault }
contract drop(int) -> (int) { ok fault }
block after made1 uses [k_0] holds [z_2]
block after made2 uses [k_0, z_2] holds [z_2, z_4]
block after out3 uses [k_0, z_4] holds [r_16, z_4]
block after done_4 uses [k_0, z_4] holds [a_5, z_4]
block after loop_5 uses [k_0, z_4] holds [a_7, z_4]
block after false7 uses [k_0, z_4, a_7, i_8] holds [a_7, z_4]
block after true8 uses [k_0, z_4, a_7, i_8] holds [a_7, z_4]
block after made9 uses [k_0, z_4, a_7, i_8] holds [a_7, z_4, z_12]
block after rel10 uses [k_0, z_4, i_8, z_12, a_7] holds [z_12, z_4]
block after failed11 uses [a_7, z_4] holds [a_7, z_4]
block after rel12 uses [a_7, z_15] holds [a_7]
block after rel13 uses [z_15]
block after used14 uses [k_0, z_4, r_16, r_17] holds [r_16, z_4]
block after rel15 uses [k_0, z_4, r_16, r_17, z_19] holds [r_16]
block after rel16 uses [k_0, z_4, r_16, r_17, z_19]
block after failed17 uses [z_2] holds [z_2]
block after rel18 uses [z_21]
block drop made1 uses [k_0] holds [z_2]
block drop made2 uses [k_0, z_2] holds [z_2, z_4]
block drop out3 uses [k_0, z_4] holds [h_17, z_4]
block drop done_4 uses [k_0, z_4] holds [a_5, z_4]
block drop loop_5 uses [k_0, z_4] holds [a_7, z_4]
block drop false7 uses [k_0, z_4, a_7, i_8] holds [a_7, z_4]
block drop true8 uses [k_0, z_4, a_7, i_8] holds [a_7, z_4]
block drop made9 uses [k_0, z_4, a_7, i_8] holds [a_7, z_4, z_12]
block drop rel10 uses [k_0, z_4, i_8, z_12, a_7] holds [z_12, z_4]
block drop failed11 uses [a_7, z_4] holds [a_7, z_4]
block drop rel12 uses [a_7, z_15] holds [a_7]
block drop rel13 uses [z_15]
block drop rel14 uses [k_0, z_4, r_16, h_17] holds [h_17]
block drop rel15 uses [k_0, z_4, r_16]
block drop failed16 uses [z_2] holds [z_2]
block drop rel17 uses [z_19]

after(int) -> (int) {
start0(k_0: int):
    ask make(1) @L1_1_9 {
        made(y_1) -> made1(y_1)
        failed(y_22) -> failed19(y_22)
    }
made1(z_2: Node):
    ask make(2) @L2_1_9 {
        made(y_3) -> made2(y_3)
        failed(y_20) -> failed17(y_20)
    }
made2(z_4: Node):
    jump loop_5(z_2, 0)
out3(r_16: Node, r_17: int):
    ask use(r_16) @L8_1_9 {
        used(y_18) -> used14(y_18)
    }
done_4(a_5: Node, i_6: int):
    jump out3(a_5, i_6)
loop_5(a_7: Node, i_8: int):
    t_9: bool = pure ltInt(i_8, k_0)
    case t_9 {
        false() -> false7()
        true() -> true8()
    }
out6():
    jump out6()
false7():
    jump done_4(a_7, i_8)
true8():
    t_10: int = pure addInt(i_8, 10)
    ask make(t_10) @L5_1_5 {
        made(y_11) -> made9(y_11)
        failed(y_14) -> failed11(y_14)
    }
made9(z_12: Node):
    ask release(a_7) @ℓ {
        reply() -> rel10()
    }
rel10():
    t_13: int = pure addInt(i_8, 1)
    jump loop_5(z_12, t_13)
failed11(z_15: Fault):
    ask release(z_4) @ℓ {
        reply() -> rel12()
    }
rel12():
    ask release(a_7) @ℓ {
        reply() -> rel13()
    }
rel13():
    end fault(z_15)
used14(z_19: int):
    ask release(z_4) @ℓ {
        reply() -> rel15()
    }
rel15():
    ask release(r_16) @ℓ {
        reply() -> rel16()
    }
rel16():
    end ok(z_19)
failed17(z_21: Fault):
    ask release(z_2) @ℓ {
        reply() -> rel18()
    }
rel18():
    end fault(z_21)
failed19(z_23: Fault):
    end fault(z_23)
}

drop(int) -> (int) {
start0(k_0: int):
    ask make(1) @L1_1_9 {
        made(y_1) -> made1(y_1)
        failed(y_20) -> failed18(y_20)
    }
made1(z_2: Node):
    ask make(2) @L2_1_9 {
        made(y_3) -> made2(y_3)
        failed(y_18) -> failed16(y_18)
    }
made2(z_4: Node):
    jump loop_5(z_2, 0)
out3(r_16: int, h_17: Node):
    ask release(z_4) @ℓ {
        reply() -> rel14()
    }
done_4(a_5: Node, i_6: int):
    jump out3(i_6, a_5)
loop_5(a_7: Node, i_8: int):
    t_9: bool = pure ltInt(i_8, k_0)
    case t_9 {
        false() -> false7()
        true() -> true8()
    }
out6():
    jump out6()
false7():
    jump done_4(a_7, i_8)
true8():
    t_10: int = pure addInt(i_8, 10)
    ask make(t_10) @L5_1_5 {
        made(y_11) -> made9(y_11)
        failed(y_14) -> failed11(y_14)
    }
made9(z_12: Node):
    ask release(a_7) @ℓ {
        reply() -> rel10()
    }
rel10():
    t_13: int = pure addInt(i_8, 1)
    jump loop_5(z_12, t_13)
failed11(z_15: Fault):
    ask release(z_4) @ℓ {
        reply() -> rel12()
    }
rel12():
    ask release(a_7) @ℓ {
        reply() -> rel13()
    }
rel13():
    end fault(z_15)
rel14():
    ask release(h_17) @ℓ {
        reply() -> rel15()
    }
rel15():
    end ok(r_16)
failed16(z_19: Fault):
    ask release(z_2) @ℓ {
        reply() -> rel17()
    }
rel17():
    end fault(z_19)
failed18(z_21: Fault):
    end fault(z_21)
}
