type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
request use(Node) { used(int) failed(Fault) fault }
contract nest(Node, int, Fault) -> (int) take [0] { ok fault }
block nest start0 holds [o_0]
block nest made1 uses [o_0, k_1, f_2] holds [o_0, z_4]
block nest made2 uses [o_0, k_1, f_2, z_4] holds [o_0, z_4, z_7]
block nest out3 uses [o_0, k_1, f_2, z_4, z_7] holds [o_0, z_4, z_7]
block nest false4 uses [o_0, k_1, f_2, z_4, z_7] holds [o_0, z_4, z_7]
block nest used5 uses [o_0, k_1, f_2, z_4, z_7] holds [o_0, z_4, z_7]
block nest failed6 uses [o_0, z_4, z_7] holds [o_0, z_4, z_7]
block nest rel7 uses [o_0, z_4, z_12] holds [o_0, z_4]
block nest rel8 uses [o_0, z_12] holds [o_0]
block nest rel9 uses [z_12]
block nest true10 uses [o_0, k_1, f_2, z_4, z_7] holds [o_0, z_4, z_7]
block nest rel11 uses [o_0, z_4, k_1] holds [o_0, z_4]
block nest rel12 uses [o_0, k_1] holds [o_0]
block nest rel13 uses [k_1]
block nest rel14 uses [o_0, k_1, f_2, z_4, z_7, r_13] holds [o_0, z_4]
block nest out15 uses [o_0, k_1, f_2, z_4, r_13, z_7] holds [o_0, z_4]
block nest false16 uses [o_0, k_1, f_2, z_4, r_13, z_7] holds [o_0, z_4]
block nest used17 uses [o_0, k_1, f_2, z_4, r_13, z_7] holds [o_0, z_4]
block nest failed18 uses [o_0, z_4] holds [o_0, z_4]
block nest rel19 uses [o_0, z_18] holds [o_0]
block nest rel20 uses [z_18]
block nest true21 uses [o_0, k_1, f_2, z_4, r_13, z_7] holds [o_0, z_4]
block nest rel22 uses [o_0, f_2] holds [o_0]
block nest rel23 uses [f_2]
block nest rel24 uses [o_0, k_1, f_2, z_4, r_13, z_7, r_19] holds [o_0]
block nest rel25 uses [r_19]
block nest failed26 uses [o_0, z_4] holds [o_0, z_4]
block nest rel27 uses [o_0, z_21] holds [o_0]
block nest rel28 uses [z_21]
block nest failed29 uses [o_0] holds [o_0]
block nest rel30 uses [z_23]

nest(Node, int, Fault) -> (int) {
start0(o_0: Node, k_1: int, f_2: Fault):
    ask make(k_1) @L1_1_2 {
        made(y_3) -> made1(y_3)
        failed(y_22) -> failed29(y_22)
    }
made1(z_4: Node):
    t_5: int = pure addInt(k_1, 1)
    ask make(t_5) @L2_1_3 {
        made(y_6) -> made2(y_6)
        failed(y_20) -> failed26(y_20)
    }
made2(z_7: Node):
    t_8: bool = pure ltInt(k_1, 0)
    case t_8 {
        false() -> false4()
        true() -> true10()
    }
out3(r_13: int):
    ask release(z_7) @ℓ {
        reply() -> rel14()
    }
false4():
    ask use(z_7) @L4_1_2 {
        used(y_9) -> used5(y_9)
        failed(y_11) -> failed6(y_11)
    }
used5(z_10: int):
    jump out3(z_10)
failed6(z_12: Fault):
    ask release(z_7) @ℓ {
        reply() -> rel7()
    }
rel7():
    ask release(z_4) @ℓ {
        reply() -> rel8()
    }
rel8():
    ask release(o_0) @ℓ {
        reply() -> rel9()
    }
rel9():
    end fault(z_12)
true10():
    ask release(z_7) @ℓ {
        reply() -> rel11()
    }
rel11():
    ask release(z_4) @ℓ {
        reply() -> rel12()
    }
rel12():
    ask release(o_0) @ℓ {
        reply() -> rel13()
    }
rel13():
    end ok(k_1)
rel14():
    t_14: bool = pure eqInt(r_13, 0)
    case t_14 {
        false() -> false16()
        true() -> true21()
    }
out15(r_19: int):
    ask release(z_4) @ℓ {
        reply() -> rel24()
    }
false16():
    ask use(z_4) @L6_1_2 {
        used(y_15) -> used17(y_15)
        failed(y_17) -> failed18(y_17)
    }
used17(z_16: int):
    jump out15(z_16)
failed18(z_18: Fault):
    ask release(z_4) @ℓ {
        reply() -> rel19()
    }
rel19():
    ask release(o_0) @ℓ {
        reply() -> rel20()
    }
rel20():
    end fault(z_18)
true21():
    ask release(z_4) @ℓ {
        reply() -> rel22()
    }
rel22():
    ask release(o_0) @ℓ {
        reply() -> rel23()
    }
rel23():
    end fault(f_2)
rel24():
    ask release(o_0) @ℓ {
        reply() -> rel25()
    }
rel25():
    end ok(r_19)
failed26(z_21: Fault):
    ask release(z_4) @ℓ {
        reply() -> rel27()
    }
rel27():
    ask release(o_0) @ℓ {
        reply() -> rel28()
    }
rel28():
    end fault(z_21)
failed29(z_23: Fault):
    ask release(o_0) @ℓ {
        reply() -> rel30()
    }
rel30():
    end fault(z_23)
}
