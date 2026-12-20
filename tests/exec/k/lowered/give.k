type Node = class
request release(Node) take [0] releases { reply() }
request two(int) { got(Node, Node) give [1, 0] }
contract f(int) -> (int) { ok }
block f got1 uses [k_0] holds [z_4, z_3]
block f rel2 uses [k_0, z_3, z_4] holds [z_4]
block f rel3 uses [k_0, z_3, z_4]

f(int) -> (int) {
start0(k_0: int):
    ask two(k_0) @L1_1_2 {
        got(y_1, y_2) -> got1(y_1, y_2)
    }
got1(z_3: Node, z_4: Node):
    ask release(z_3) @ℓ {
        reply() -> rel2()
    }
rel2():
    ask release(z_4) @ℓ {
        reply() -> rel3()
    }
rel3():
    end ok(k_0)
}
