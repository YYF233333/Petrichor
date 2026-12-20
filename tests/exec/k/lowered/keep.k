type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
request consume(Node) take [0] { done() }
contract keep(int) -> (int) { ok fault }
block keep made1 uses [k_0] holds [z_2]
block keep made2 uses [k_0, z_2] holds [z_2, z_4]
block keep rel3 uses [k_0, z_2, z_4] holds [z_4]
block keep done4 uses [k_0, z_4, z_2]
block keep failed5 uses [z_2] holds [z_2]
block keep rel6 uses [z_6]

keep(int) -> (int) {
start0(k_0: int):
    ask make(k_0) @L1_1_2 {
        made(y_1) -> made1(y_1)
        failed(y_7) -> failed7(y_7)
    }
made1(z_2: Node):
    ask make(k_0) @L2_1_2 {
        made(y_3) -> made2(y_3)
        failed(y_5) -> failed5(y_5)
    }
made2(z_4: Node):
    ask release(z_2) @ℓ {
        reply() -> rel3()
    }
rel3():
    ask consume(z_4) @L3_1_2 {
        done() -> done4()
    }
done4():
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
