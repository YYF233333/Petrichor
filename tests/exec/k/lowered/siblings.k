type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
contract ping(int) -> (int) { ok fault }
block ping made1 uses [k_0] holds [z_2]
block ping made2 uses [k_0, z_2] holds [z_2, z_4]
block ping even_4 uses [k_0, z_4] holds [a_5, z_4]
block ping odd_5 uses [k_0, z_4] holds [a_7, z_4]
block ping false7 uses [k_0, z_4, a_5, i_6] holds [a_5, z_4]
block ping rel8 uses [a_5, i_6] holds [a_5]
block ping rel9 uses [i_6]
block ping true10 uses [k_0, z_4, a_5, i_6] holds [a_5, z_4]
block ping made11 uses [k_0, z_4, a_7, j_8] holds [a_7, z_4, z_13]
block ping rel12 uses [k_0, z_4, j_8, z_13] holds [z_13, z_4]
block ping failed13 uses [a_7, z_4] holds [a_7, z_4]
block ping rel14 uses [a_7, z_16] holds [a_7]
block ping rel15 uses [z_16]
block ping failed16 uses [z_2] holds [z_2]
block ping rel17 uses [z_18]

ping(int) -> (int) {
start0(k_0: int):
    ask make(1) @L1_1_9 {
        made(y_1) -> made1(y_1)
        failed(y_19) -> failed18(y_19)
    }
made1(z_2: Node):
    ask make(2) @L2_1_9 {
        made(y_3) -> made2(y_3)
        failed(y_17) -> failed16(y_17)
    }
made2(z_4: Node):
    jump even_4(z_2, 0)
out3():
    jump out3()
even_4(a_5: Node, i_6: int):
    t_9: bool = pure ltInt(i_6, k_0)
    case t_9 {
        false() -> false7()
        true() -> true10()
    }
odd_5(a_7: Node, j_8: int):
    t_11: int = pure addInt(j_8, 10)
    ask make(t_11) @L7_1_5 {
        made(y_12) -> made11(y_12)
        failed(y_15) -> failed13(y_15)
    }
out6():
    jump out6()
false7():
    ask release(z_4) @ℓ {
        reply() -> rel8()
    }
rel8():
    ask release(a_5) @ℓ {
        reply() -> rel9()
    }
rel9():
    end ok(i_6)
true10():
    t_10: int = pure addInt(i_6, 1)
    jump odd_5(a_5, t_10)
made11(z_13: Node):
    ask release(a_7) @ℓ {
        reply() -> rel12()
    }
rel12():
    t_14: int = pure addInt(j_8, 1)
    jump even_4(z_13, t_14)
failed13(z_16: Fault):
    ask release(z_4) @ℓ {
        reply() -> rel14()
    }
rel14():
    ask release(a_7) @ℓ {
        reply() -> rel15()
    }
rel15():
    end fault(z_16)
failed16(z_18: Fault):
    ask release(z_2) @ℓ {
        reply() -> rel17()
    }
rel17():
    end fault(z_18)
failed18(z_20: Fault):
    end fault(z_20)
}
