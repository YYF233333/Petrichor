type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
contract steal(int) -> (int) { ok fault }
block steal made1 uses [k_0]
block steal made2 uses [k_0, z_2]
block steal rel3 uses [k_0, z_4]
block steal rel4 uses [k_0]
block steal failed5 uses [z_2]
block steal rel6 uses [z_6]

steal(int) -> (int) {
start0(k_0: int):
    ask make(1) @steal#func_1 {
        made(y_1) -> made1(y_1)
        failed(y_7) -> failed7(y_7)
    }
made1(z_2: Node):
    ask make(2) @steal#func_2 {
        made(y_3) -> made2(y_3)
        failed(y_5) -> failed5(y_5)
    }
made2(z_4: Node):
    ask release(z_2) @ℓ {
        reply() -> rel3()
    }
rel3():
    ask release(z_4) @ℓ {
        reply() -> rel4()
    }
rel4():
    end ok(k_0)
failed5(z_6: Fault):
    ask release(z_2) @ℓ {
        reply() -> rel6()
    }
rel6():
    end fault(z_6)
failed7(z_8: Fault):
    end fault(z_8)
}
