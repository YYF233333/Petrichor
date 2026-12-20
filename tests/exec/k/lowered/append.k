type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
request use(Node) { used(int) }
contract acc(int) -> (int) { ok fault }
block acc made1 uses [k_0] holds [z_2]
block acc out2 uses [k_0, z_2] holds [z_2, h_20]
block acc loop_3 uses [k_0, z_2] holds [z_2, x_3]
block acc out4 uses [k_0, z_2, x_3, i_4] holds [z_2, x_3]
block acc false5 uses [k_0, z_2, x_3, i_4] holds [z_2, x_3]
block acc used6 uses [k_0, z_2, x_3, i_4] holds [z_2, x_3]
block acc true7 uses [k_0, z_2, x_3, i_4] holds [z_2, x_3]
block acc made8 uses [k_0, z_2, x_3, i_4] holds [z_2, x_3, z_10]
block acc rel9 uses [k_0, z_2, i_4, z_10, x_3] holds [z_2, z_10]
block acc failed10 uses [z_2, x_3] holds [z_2, x_3]
block acc rel11 uses [z_2, z_13] holds [z_2]
block acc rel12 uses [z_13]
block acc made13 uses [k_0, z_2] holds [z_2, z_16]
block acc failed14 uses [z_2] holds [z_2]
block acc rel15 uses [z_18]
block acc rel16 uses [k_0, z_2, r_19] holds [z_2]
block acc rel17 uses [k_0, z_2, r_19]

acc(int) -> (int) {
start0(k_0: int):
    ask make(1) @L1_1_9 {
        made(y_1) -> made1(y_1)
        failed(y_21) -> failed18(y_21)
    }
made1(z_2: Node):
    ask make(2) @L6_1_9 {
        made(y_15) -> made13(y_15)
        failed(y_17) -> failed14(y_17)
    }
out2(r_19: int, h_20: Node):
    ask release(h_20) @ℓ {
        reply() -> rel16()
    }
loop_3(x_3: Node, i_4: int):
    t_5: bool = pure ltInt(i_4, k_0)
    case t_5 {
        false() -> false5()
        true() -> true7()
    }
out4(r_14: int):
    jump out2(r_14, x_3)
false5():
    ask use(x_3) @L4_1_9 {
        used(y_6) -> used6(y_6)
    }
used6(z_7: int):
    jump out4(i_4)
true7():
    t_8: int = pure addInt(i_4, 10)
    ask make(t_8) @L5_1_5 {
        made(y_9) -> made8(y_9)
        failed(y_12) -> failed10(y_12)
    }
made8(z_10: Node):
    ask release(x_3) @ℓ {
        reply() -> rel9()
    }
rel9():
    t_11: int = pure addInt(i_4, 1)
    jump loop_3(z_10, t_11)
failed10(z_13: Fault):
    ask release(x_3) @ℓ {
        reply() -> rel11()
    }
rel11():
    ask release(z_2) @ℓ {
        reply() -> rel12()
    }
rel12():
    end fault(z_13)
made13(z_16: Node):
    jump loop_3(z_16, 0)
failed14(z_18: Fault):
    ask release(z_2) @ℓ {
        reply() -> rel15()
    }
rel15():
    end fault(z_18)
rel16():
    ask release(z_2) @ℓ {
        reply() -> rel17()
    }
rel17():
    end ok(r_19)
failed18(z_22: Fault):
    end fault(z_22)
}
