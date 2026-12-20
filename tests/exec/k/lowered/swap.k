type Node = class
storage child(Node): Node own
request release(Node) take [0] releases { reply() }
request consume(Node) take [0] { done() }
contract replace(Node, Node) -> (bool) take [0, 1] { ok }
contract clear(Node) -> (bool) { ok }
block replace start0 holds [o_0, n_1]
block replace out1 uses [o_0, n_1, old_2] holds [o_0]
block replace Empty2 uses [o_0, n_1, old_2] holds [o_0]
block replace Full3 uses [o_0, n_1, old_2] holds [o_0, z_3]
block replace done4 uses [o_0, n_1, old_2, z_3] holds [o_0]
block replace rel5 uses [r_5]
block clear rel1 uses [o_0, old_1]
block clear rel2 uses [o_0, old_1] holds [o_2]

replace(Node, Node) -> (bool) {
start0(o_0: Node, n_1: Node):
    old_2: Empty+Node = swap child(o_0, Full(n_1))
    case old_2 {
        Empty() -> Empty2()
        Full(c_4) -> Full3(c_4)
    }
out1(r_5: bool):
    ask release(o_0) @ℓ {
        reply() -> rel5()
    }
Empty2():
    jump out1(false)
Full3(z_3: Node):
    ask consume(z_3) @L2_1_2 {
        done() -> done4()
    }
done4():
    jump out1(true)
rel5():
    end ok(r_5)
}

clear(Node) -> (bool) {
start0(o_0: Node):
    old_1: Empty+Node = swap child(o_0, Empty)
    case old_1 {
        Empty() -> rel1()
        Full(o_3) -> rel2(o_3)
    }
rel1():
    end ok(true)
rel2(o_2: Node):
    ask release(o_2) @ℓ {
        reply() -> rel1()
    }
}
