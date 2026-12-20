type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
request wait(Node) { reply(Ticket[int]) }
contract body(Node, int) -> (Node) ctx run final take [0] { ok give [0] fault stop }
block body start0 holds [o_0]
block body made1 uses [o_0, k_1] holds [o_0, z_3]
block body made2 uses [o_0, k_1, z_3] holds [o_0, z_3, z_5]
block body made3 uses [o_0, k_1, z_3, z_5] holds [o_0, z_3, z_5, z_7]
block body reply4 uses [o_0, k_1, z_3, z_5, z_7] holds [o_0, z_3, z_5, z_7]
block body woke5 uses [o_0, k_1, z_3, z_5, z_7, z_9] holds [o_0, z_3, z_5, z_7]
block body stopped6 uses [o_0, z_3, z_5, z_7] holds [o_0, z_3, z_5, z_7]
block body failed7 uses [o_0, z_3, z_5] holds [o_0, z_3, z_5]
block body failed8 uses [o_0, z_3] holds [o_0, z_3]
block body failed9 uses [o_0] holds [o_0]

body(Node, int) -> (Node) {
start0(o_0: Node, k_1: int):
    ask make(k_1) @L2_1_2 {
        made(y_2) -> made1(y_2)
        failed(y_18) -> failed9(y_18)
    }
made1(z_3: Node):
    ask make(k_1) @L3_1_2 {
        made(y_4) -> made2(y_4)
        failed(y_16) -> failed8(y_16)
    }
made2(z_5: Node):
    ask make(k_1) @L4_1_2 {
        made(y_6) -> made3(y_6)
        failed(y_14) -> failed7(y_14)
    }
made3(z_7: Node):
    ask wait(z_7) @L5_1_2 {
        reply(y_8) -> reply4(y_8)
    }
reply4(z_9: Ticket[int]):
    park z_9 {
        resume(v_12) -> woke5(v_12),
        stop(why_13) -> stopped6(why_13)
    }
woke5(z_10: int):
    end ok(z_7) hand(o_0, z_3, z_5)
stopped6(z_11: Reason):
    end stop(z_11) hand(o_0, z_3, z_5, z_7)
failed7(z_15: Fault):
    end fault(z_15) hand(o_0, z_3, z_5)
failed8(z_17: Fault):
    end fault(z_17) hand(o_0, z_3)
failed9(z_19: Fault):
    end fault(z_19) hand(o_0)
}
