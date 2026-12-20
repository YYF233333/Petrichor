type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
request use(Node) { used(int) failed(Fault) fault }
contract pick(bool, int) -> (int) { ok fault }
block pick out1 uses [c_0, k_1] holds [r_11]
block pick false2 uses [c_0, k_1]
block pick made3 uses [c_0, k_1] holds [z_3]
block pick true5 uses [c_0, k_1]
block pick made6 uses [c_0, k_1] holds [z_8]
block pick used8 uses [c_0, k_1, r_11] holds [r_11]
block pick rel9 uses [c_0, k_1, r_11, z_13]
block pick failed10 uses [r_11] holds [r_11]
block pick rel11 uses [z_15]

pick(bool, int) -> (int) {
start0(c_0: bool, k_1: int):
    case c_0 {
        false() -> false2()
        true() -> true5()
    }
out1(r_11: Node):
    ask use(r_11) @L3_1_2 {
        used(y_12) -> used8(y_12)
        failed(y_14) -> failed10(y_14)
    }
false2():
    ask make(k_1) @L1_1_2 {
        made(y_2) -> made3(y_2)
        failed(y_4) -> failed4(y_4)
    }
made3(z_3: Node):
    jump out1(z_3)
failed4(z_5: Fault):
    end fault(z_5)
true5():
    t_6: int = pure addInt(k_1, 1)
    ask make(t_6) @L2_1_3 {
        made(y_7) -> made6(y_7)
        failed(y_9) -> failed7(y_9)
    }
made6(z_8: Node):
    jump out1(z_8)
failed7(z_10: Fault):
    end fault(z_10)
used8(z_13: int):
    ask release(r_11) @ℓ {
        reply() -> rel9()
    }
rel9():
    end ok(z_13)
failed10(z_15: Fault):
    ask release(r_11) @ℓ {
        reply() -> rel11()
    }
rel11():
    end fault(z_15)
}
