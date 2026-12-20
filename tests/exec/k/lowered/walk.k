type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
contract walk(Node, int) -> (int) take [0] { ok fault }
block walk start0 holds [o_0]
block walk made1 uses [o_0, k_1] holds [o_0, z_3]
block walk again_3 uses [o_0, k_1, z_3] holds [o_0, z_3]
block walk made4 uses [o_0, k_1, z_3, i_4] holds [o_0, z_3, z_6]
block walk false6 uses [o_0, k_1, z_3, i_4, z_6] holds [o_0, z_3, z_6]
block walk rel7 uses [o_0, z_3, i_4] holds [o_0, z_3]
block walk rel8 uses [o_0, i_4] holds [o_0]
block walk rel9 uses [i_4]
block walk true10 uses [o_0, k_1, z_3, i_4, z_6] holds [o_0, z_3, z_6]
block walk rel11 uses [o_0, k_1, z_3, i_4, z_6, t_8] holds [o_0, z_3]
block walk failed12 uses [o_0, z_3] holds [o_0, z_3]
block walk rel13 uses [o_0, z_10] holds [o_0]
block walk rel14 uses [z_10]
block walk failed15 uses [o_0] holds [o_0]
block walk rel16 uses [z_12]

walk(Node, int) -> (int) {
start0(o_0: Node, k_1: int):
    ask make(k_1) @L1_1_2 {
        made(y_2) -> made1(y_2)
        failed(y_11) -> failed15(y_11)
    }
made1(z_3: Node):
    jump again_3(0)
out2():
    jump out2()
again_3(i_4: int):
    ask make(i_4) @L2_1_2 {
        made(y_5) -> made4(y_5)
        failed(y_9) -> failed12(y_9)
    }
made4(z_6: Node):
    t_7: bool = pure ltInt(i_4, k_1)
    case t_7 {
        false() -> false6()
        true() -> true10()
    }
out5():
    jump out5()
false6():
    ask release(z_6) @ℓ {
        reply() -> rel7()
    }
rel7():
    ask release(z_3) @ℓ {
        reply() -> rel8()
    }
rel8():
    ask release(o_0) @ℓ {
        reply() -> rel9()
    }
rel9():
    end ok(i_4)
true10():
    t_8: int = pure addInt(i_4, 1)
    ask release(z_6) @ℓ {
        reply() -> rel11()
    }
rel11():
    jump again_3(t_8)
failed12(z_10: Fault):
    ask release(z_3) @ℓ {
        reply() -> rel13()
    }
rel13():
    ask release(o_0) @ℓ {
        reply() -> rel14()
    }
rel14():
    end fault(z_10)
failed15(z_12: Fault):
    ask release(o_0) @ℓ {
        reply() -> rel16()
    }
rel16():
    end fault(z_12)
}
