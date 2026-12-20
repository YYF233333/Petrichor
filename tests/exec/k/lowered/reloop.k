type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
contract spin(int) -> (int) { ok fault }
block spin made1 uses [k_0] holds [z_2]
block spin made2 uses [k_0, z_2] holds [z_2, z_4]
block spin done_4 uses [k_0, z_4] holds [a_5, z_4]
block spin loop_5 uses [k_0, z_4] holds [a_7, z_4]
block spin rel6 uses [a_5, n_6] holds [a_5]
block spin rel7 uses [n_6]
block spin false9 uses [k_0, z_4, a_7, i_8] holds [a_7, z_4]
block spin true10 uses [k_0, z_4, a_7, i_8] holds [a_7, z_4]
block spin made11 uses [k_0, z_4, a_7, i_8] holds [a_7, z_4, z_12]
block spin rel12 uses [k_0, z_4, i_8, z_12, a_7] holds [z_12, z_4]
block spin failed13 uses [a_7, z_4] holds [a_7, z_4]
block spin rel14 uses [a_7, z_15] holds [a_7]
block spin rel15 uses [z_15]
block spin failed16 uses [z_2] holds [z_2]
block spin rel17 uses [z_17]

spin(int) -> (int) {
start0(k_0: int):
    ask make(1) @L1_1_9 {
        made(y_1) -> made1(y_1)
        failed(y_18) -> failed18(y_18)
    }
made1(z_2: Node):
    ask make(2) @L2_1_9 {
        made(y_3) -> made2(y_3)
        failed(y_16) -> failed16(y_16)
    }
made2(z_4: Node):
    jump loop_5(z_2, 0)
out3():
    jump out3()
done_4(a_5: Node, n_6: int):
    ask release(z_4) @ℓ {
        reply() -> rel6()
    }
loop_5(a_7: Node, i_8: int):
    t_9: bool = pure ltInt(i_8, k_0)
    case t_9 {
        false() -> false9()
        true() -> true10()
    }
rel6():
    ask release(a_5) @ℓ {
        reply() -> rel7()
    }
rel7():
    end ok(n_6)
out8():
    jump out8()
false9():
    jump done_4(a_7, i_8)
true10():
    t_10: int = pure addInt(i_8, 10)
    ask make(t_10) @L5_1_5 {
        made(y_11) -> made11(y_11)
        failed(y_14) -> failed13(y_14)
    }
made11(z_12: Node):
    ask release(a_7) @ℓ {
        reply() -> rel12()
    }
rel12():
    t_13: int = pure addInt(i_8, 1)
    jump loop_5(z_12, t_13)
failed13(z_15: Fault):
    ask release(z_4) @ℓ {
        reply() -> rel14()
    }
rel14():
    ask release(a_7) @ℓ {
        reply() -> rel15()
    }
rel15():
    end fault(z_15)
failed16(z_17: Fault):
    ask release(z_2) @ℓ {
        reply() -> rel17()
    }
rel17():
    end fault(z_17)
failed18(z_19: Fault):
    end fault(z_19)
}
