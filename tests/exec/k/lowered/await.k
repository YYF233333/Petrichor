type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
request use(Node) { used(int) failed(Fault) fault }
request wait(Node) { reply(Ticket[int]) }
contract task(Node, int) -> (int) ctx run take [0] { ok fault stop }
block task start0 holds [o_0]
block task made1 uses [o_0, k_1] holds [o_0, z_3]
block task reply2 uses [o_0, k_1, z_3] holds [o_0, z_3]
block task made3 uses [o_0, k_1, z_3, z_5] holds [o_0, z_3, z_7]
block task woke4 uses [o_0, k_1, z_3, z_5, z_7] holds [o_0, z_3, z_7]
block task used5 uses [o_0, k_1, z_3, z_5, z_7, z_8] holds [o_0, z_3, z_7]
block task rel6 uses [o_0, k_1, z_3, z_5, z_7, t_11] holds [o_0, z_3]
block task rel7 uses [o_0, k_1, z_3, z_5, t_11, z_7] holds [o_0]
block task rel8 uses [t_11]
block task failed9 uses [o_0, z_3, z_7] holds [o_0, z_3, z_7]
block task rel10 uses [o_0, z_3, z_13] holds [o_0, z_3]
block task rel11 uses [o_0, z_13] holds [o_0]
block task rel12 uses [z_13]
block task stopped13 uses [o_0, z_3, z_7] holds [o_0, z_3, z_7]
block task rel14 uses [o_0, z_3, z_14] holds [o_0, z_3]
block task rel15 uses [o_0, z_14] holds [o_0]
block task rel16 uses [z_14]
block task failed17 uses [o_0, z_3] holds [o_0, z_3]
block task rel18 uses [o_0, z_18] holds [o_0]
block task rel19 uses [z_18]
block task failed20 uses [o_0] holds [o_0]
block task rel21 uses [z_20]

task(Node, int) -> (int) {
start0(o_0: Node, k_1: int):
    ask make(k_1) @L1_1_2 {
        made(y_2) -> made1(y_2)
        failed(y_19) -> failed20(y_19)
    }
made1(z_3: Node):
    ask wait(z_3) @L2_1_2 {
        reply(y_4) -> reply2(y_4)
    }
reply2(z_5: Ticket[int]):
    ask make(k_1) @L3_1_2 {
        made(y_6) -> made3(y_6)
        failed(y_17) -> failed17(y_17)
    }
made3(z_7: Node):
    park z_5 {
        resume(v_15) -> woke4(v_15),
        stop(why_16) -> stopped13(why_16)
    }
woke4(z_8: int):
    ask use(z_7) @L4_1_3 {
        used(y_9) -> used5(y_9)
        failed(y_12) -> failed9(y_12)
    }
used5(z_10: int):
    t_11: int = pure addInt(z_8, z_10)
    ask release(z_7) @ℓ {
        reply() -> rel6()
    }
rel6():
    ask release(z_3) @ℓ {
        reply() -> rel7()
    }
rel7():
    ask release(o_0) @ℓ {
        reply() -> rel8()
    }
rel8():
    end ok(t_11)
failed9(z_13: Fault):
    ask release(z_7) @ℓ {
        reply() -> rel10()
    }
rel10():
    ask release(z_3) @ℓ {
        reply() -> rel11()
    }
rel11():
    ask release(o_0) @ℓ {
        reply() -> rel12()
    }
rel12():
    end fault(z_13)
stopped13(z_14: Reason):
    ask release(z_7) @ℓ {
        reply() -> rel14()
    }
rel14():
    ask release(z_3) @ℓ {
        reply() -> rel15()
    }
rel15():
    ask release(o_0) @ℓ {
        reply() -> rel16()
    }
rel16():
    end stop(z_14)
failed17(z_18: Fault):
    ask release(z_3) @ℓ {
        reply() -> rel18()
    }
rel18():
    ask release(o_0) @ℓ {
        reply() -> rel19()
    }
rel19():
    end fault(z_18)
failed20(z_20: Fault):
    ask release(o_0) @ℓ {
        reply() -> rel21()
    }
rel21():
    end fault(z_20)
}
