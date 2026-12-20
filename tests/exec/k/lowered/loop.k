type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
request use(Node) { used(int) failed(Fault) fault }
contract count(Node, int) -> (int) take [0] { ok fault }
block count start0 holds [o_0]
block count loop_2 uses [o_0, k_1] holds [o_0]
block count done_3 uses [o_0, k_1] holds [o_0]
block count false5 uses [o_0, k_1, i_2, acc_3] holds [o_0]
block count true6 uses [o_0, k_1, i_2, acc_3] holds [o_0]
block count made7 uses [o_0, k_1, i_2, acc_3] holds [o_0, z_7]
block count used8 uses [o_0, k_1, i_2, acc_3, z_7] holds [o_0, z_7]
block count false10 uses [o_0, k_1, i_2, acc_3, z_7, z_9] holds [o_0, z_7]
block count rel11 uses [o_0, k_1, i_2, acc_3, z_7, z_9, t_11, t_12] holds [o_0]
block count true12 uses [o_0, k_1, i_2, acc_3, z_7, z_9] holds [o_0, z_7]
block count rel13 uses [o_0, k_1, i_2, acc_3, z_7, z_9] holds [o_0]
block count failed14 uses [o_0, z_7] holds [o_0, z_7]
block count rel15 uses [o_0, z_14] holds [o_0]
block count rel16 uses [z_14]
block count failed17 uses [o_0] holds [o_0]
block count rel18 uses [z_16]
block count rel19 uses [r_4]

count(Node, int) -> (int) {
start0(o_0: Node, k_1: int):
    jump loop_2(0, 0)
out1():
    jump out1()
loop_2(i_2: int, acc_3: int):
    t_5: bool = pure ltInt(i_2, k_1)
    case t_5 {
        false() -> false5()
        true() -> true6()
    }
done_3(r_4: int):
    ask release(o_0) @ℓ {
        reply() -> rel19()
    }
out4():
    jump out4()
false5():
    jump done_3(acc_3)
true6():
    ask make(i_2) @L2_1_2 {
        made(y_6) -> made7(y_6)
        failed(y_15) -> failed17(y_15)
    }
made7(z_7: Node):
    ask use(z_7) @L3_1_2 {
        used(y_8) -> used8(y_8)
        failed(y_13) -> failed14(y_13)
    }
used8(z_9: int):
    t_10: bool = pure eqInt(z_9, 0)
    case t_10 {
        false() -> false10()
        true() -> true12()
    }
out9():
    jump out9()
false10():
    t_11: int = pure addInt(i_2, 1)
    t_12: int = pure addInt(acc_3, z_9)
    ask release(z_7) @ℓ {
        reply() -> rel11()
    }
rel11():
    jump loop_2(t_11, t_12)
true12():
    ask release(z_7) @ℓ {
        reply() -> rel13()
    }
rel13():
    jump done_3(acc_3)
failed14(z_14: Fault):
    ask release(z_7) @ℓ {
        reply() -> rel15()
    }
rel15():
    ask release(o_0) @ℓ {
        reply() -> rel16()
    }
rel16():
    end fault(z_14)
failed17(z_16: Fault):
    ask release(o_0) @ℓ {
        reply() -> rel18()
    }
rel18():
    end fault(z_16)
rel19():
    end ok(r_4)
}
