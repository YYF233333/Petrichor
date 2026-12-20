type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
contract three(int) -> (int) { ok fault }
contract later(int) -> (int) { ok fault }
contract body(int) -> (int) ctx run final { ok fault stop }
block three made1 uses [k_0] holds [z_2]
block three made2 uses [k_0, z_2] holds [z_2, z_4]
block three made3 uses [k_0, z_2, z_4] holds [z_2, z_4, z_6]
block three rel4 uses [k_0, z_4, z_6] holds [z_6, z_4]
block three rel5 uses [k_0, z_4, z_6] holds [z_6]
block three rel6 uses [k_0, z_4, z_6]
block three failed7 uses [z_2, z_4] holds [z_2, z_4]
block three rel8 uses [z_2, z_8] holds [z_2]
block three rel9 uses [z_8]
block three failed10 uses [z_2] holds [z_2]
block three rel11 uses [z_10]
block later made1 uses [k_0, u_1] holds [u_1, z_3]
block later made2 uses [k_0, u_1, z_3] holds [u_1, z_3, z_5]
block later rel3 uses [k_0, z_3, z_5] holds [z_5, z_3]
block later rel4 uses [k_0, z_3, z_5] holds [z_5]
block later rel5 uses [k_0, z_3, z_5]
block later rel6 uses [k_0, z_3, z_5] holds [z_5, z_3, o_6]
block later failed7 uses [u_1, z_3] holds [u_1, z_3]
block later rel8 uses [u_1, z_9] holds [u_1]
block later rel9 uses [z_9]
block later rel10 uses [z_9] holds [o_10]
block later failed11 uses [u_1] holds [u_1]
block later rel12 uses [z_13]
block later rel13 uses [z_13] holds [o_14]
block body made1 uses [k_0] holds [z_2]
block body made2 uses [k_0, z_2] holds [z_2, z_4]
block body made3 uses [k_0, z_2, z_4] holds [z_2, z_4, z_6]
block body rel4 uses [k_0, z_4, z_6] holds [z_6, z_4]
block body failed5 uses [z_2, z_4] holds [z_2, z_4]
block body failed6 uses [z_2] holds [z_2]

three(int) -> (int) {
start0(k_0: int):
    ask make(1) @L1_1_9 {
        made(y_1) -> made1(y_1)
        failed(y_11) -> failed12(y_11)
    }
made1(z_2: Node):
    ask make(2) @L2_1_9 {
        made(y_3) -> made2(y_3)
        failed(y_9) -> failed10(y_9)
    }
made2(z_4: Node):
    ask make(3) @L3_1_5 {
        made(y_5) -> made3(y_5)
        failed(y_7) -> failed7(y_7)
    }
made3(z_6: Node):
    ask release(z_2) @ℓ {
        reply() -> rel4()
    }
rel4():
    ask release(z_4) @ℓ {
        reply() -> rel5()
    }
rel5():
    ask release(z_6) @ℓ {
        reply() -> rel6()
    }
rel6():
    end ok(k_0)
failed7(z_8: Fault):
    ask release(z_4) @ℓ {
        reply() -> rel8()
    }
rel8():
    ask release(z_2) @ℓ {
        reply() -> rel9()
    }
rel9():
    end fault(z_8)
failed10(z_10: Fault):
    ask release(z_2) @ℓ {
        reply() -> rel11()
    }
rel11():
    end fault(z_10)
failed12(z_12: Fault):
    end fault(z_12)
}

later(int) -> (int) {
start0(k_0: int):
    u_1: Empty+Node = hold Empty
    ask make(2) @L2_1_9 {
        made(y_2) -> made1(y_2)
        failed(y_12) -> failed11(y_12)
    }
made1(z_3: Node):
    ask make(3) @L3_1_5 {
        made(y_4) -> made2(y_4)
        failed(y_8) -> failed7(y_8)
    }
made2(z_5: Node):
    case u_1 {
        Empty() -> rel3()
        Full(o_7) -> rel6(o_7)
    }
rel3():
    ask release(z_3) @ℓ {
        reply() -> rel4()
    }
rel4():
    ask release(z_5) @ℓ {
        reply() -> rel5()
    }
rel5():
    end ok(k_0)
rel6(o_6: Node):
    ask release(o_6) @ℓ {
        reply() -> rel3()
    }
failed7(z_9: Fault):
    ask release(z_3) @ℓ {
        reply() -> rel8()
    }
rel8():
    case u_1 {
        Empty() -> rel9()
        Full(o_11) -> rel10(o_11)
    }
rel9():
    end fault(z_9)
rel10(o_10: Node):
    ask release(o_10) @ℓ {
        reply() -> rel9()
    }
failed11(z_13: Fault):
    case u_1 {
        Empty() -> rel12()
        Full(o_15) -> rel13(o_15)
    }
rel12():
    end fault(z_13)
rel13(o_14: Node):
    ask release(o_14) @ℓ {
        reply() -> rel12()
    }
}

body(int) -> (int) {
start0(k_0: int):
    ask make(1) @L1_1_9 {
        made(y_1) -> made1(y_1)
        failed(y_11) -> failed7(y_11)
    }
made1(z_2: Node):
    ask make(2) @L2_1_9 {
        made(y_3) -> made2(y_3)
        failed(y_9) -> failed6(y_9)
    }
made2(z_4: Node):
    ask make(3) @L3_1_5 {
        made(y_5) -> made3(y_5)
        failed(y_7) -> failed5(y_7)
    }
made3(z_6: Node):
    ask release(z_2) @ℓ {
        reply() -> rel4()
    }
rel4():
    end ok(k_0) hand(z_6, z_4)
failed5(z_8: Fault):
    end fault(z_8) hand(z_2, z_4)
failed6(z_10: Fault):
    end fault(z_10) hand(z_2)
failed7(z_12: Fault):
    end fault(z_12)
}
