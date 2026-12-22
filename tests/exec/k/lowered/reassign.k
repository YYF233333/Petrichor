type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) }
contract three(int) -> (int) { ok fault }
contract later(int) -> (int) { ok fault }
contract body(int) -> (int) ctx run final { ok fault stop }
block three made1 uses [k_0]
block three made2 uses [k_0, z_2]
block three made3 uses [k_0, z_2, z_4]
block three rel4 uses [k_0, z_4, z_6]
block three rel5 uses [k_0, z_6]
block three rel6 uses [k_0]
block three failed7 uses [z_2, z_4]
block three rel8 uses [z_2, z_8]
block three rel9 uses [z_8]
block three failed10 uses [z_2]
block three rel11 uses [z_10]
block later made1 uses [k_0, t_1]
block later made2 uses [k_0, t_1, z_3]
block later rel3 uses [k_0, z_3, z_5]
block later used4 uses [k_0, z_3, z_5]
block later rel5 uses [k_0, z_5, z_7]
block later rel6 uses [k_0, z_7]
block later rel7 uses [k_0, z_3, z_5]
block later failed8 uses [t_1, z_3]
block later rel9 uses [t_1, z_11]
block later rel10 uses [z_11]
block later rel11 uses [z_11]
block later failed12 uses [t_1]
block later rel13 uses [z_15]
block later rel14 uses [z_15]
block body made1 uses [k_0]
block body made2 uses [k_0, z_2]
block body made3 uses [k_0, z_2, z_4]
block body rel4 uses [k_0, z_4, z_6]
block body failed5 uses [z_2, z_4]
block body failed6 uses [z_2]

three(int) -> (int) {
start0(k_0: int):
    ask make(1) @three#func_1 {
        made(y_1) -> made1(y_1)
        failed(y_11) -> failed12(y_11)
    }
made1(z_2: Node):
    ask make(2) @three#func_2 {
        made(y_3) -> made2(y_3)
        failed(y_9) -> failed10(y_9)
    }
made2(z_4: Node):
    ask make(3) @three#func_3 {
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
    t_1: Empty+Node = pure Empty()
    ask make(2) @later#func_2 {
        made(y_2) -> made1(y_2)
        failed(y_14) -> failed12(y_14)
    }
made1(z_3: Node):
    ask make(3) @later#func_3 {
        made(y_4) -> made2(y_4)
        failed(y_10) -> failed8(y_10)
    }
made2(z_5: Node):
    case t_1 {
        Empty() -> rel3()
        Full(o_9) -> rel7(o_9)
    }
rel3():
    ask use(z_5) @later#func_4 {
        used(y_6) -> used4(y_6)
    }
used4(z_7: int):
    ask release(z_3) @ℓ {
        reply() -> rel5()
    }
rel5():
    ask release(z_5) @ℓ {
        reply() -> rel6()
    }
rel6():
    end ok(z_7)
rel7(o_8: Node):
    ask release(o_8) @ℓ {
        reply() -> rel3()
    }
failed8(z_11: Fault):
    ask release(z_3) @ℓ {
        reply() -> rel9()
    }
rel9():
    case t_1 {
        Empty() -> rel10()
        Full(o_13) -> rel11(o_13)
    }
rel10():
    end fault(z_11)
rel11(o_12: Node):
    ask release(o_12) @ℓ {
        reply() -> rel10()
    }
failed12(z_15: Fault):
    case t_1 {
        Empty() -> rel13()
        Full(o_17) -> rel14(o_17)
    }
rel13():
    end fault(z_15)
rel14(o_16: Node):
    ask release(o_16) @ℓ {
        reply() -> rel13()
    }
}

body(int) -> (int) {
start0(k_0: int):
    ask make(1) @body#func_1 {
        made(y_1) -> made1(y_1)
        failed(y_11) -> failed7(y_11)
    }
made1(z_2: Node):
    ask make(2) @body#func_2 {
        made(y_3) -> made2(y_3)
        failed(y_9) -> failed6(y_9)
    }
made2(z_4: Node):
    ask make(3) @body#func_3 {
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
