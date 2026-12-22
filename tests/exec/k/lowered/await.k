type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) failed(Fault) fault }
request wait(Node) borrow [0] { reply(Ticket[int]) }
contract task(Node, int) -> (int) ctx run final { ok fault stop }
block task made1 uses [o_0, k_1]
block task reply2 uses [o_0, k_1, z_3]
block task made3 uses [o_0, k_1, z_3, z_5]
block task woke4 uses [o_0, k_1, z_3, z_5, z_7]
block task used5 uses [o_0, k_1, z_3, z_5, z_7, z_8]
block task rel6 uses [o_0, k_1, z_3, z_5, t_11]
block task rel7 uses [o_0, k_1, z_5, t_11]
block task failed8 uses [o_0, z_3, z_7]
block task stopped9 uses [o_0, z_3, z_7]
block task failed10 uses [o_0, z_3]
block task failed11 uses [o_0]

task(Node, int) -> (int) {
start0(o_0: Node, k_1: int):
    ask make(k_1) @task#func_1 {
        made(y_2) -> made1(y_2)
        failed(y_19) -> failed11(y_19)
    }
made1(z_3: Node):
    ask wait(z_3) @task#func_2 {
        reply(y_4) -> reply2(y_4)
    }
reply2(z_5: Ticket[int]):
    ask make(k_1) @task#func_3 {
        made(y_6) -> made3(y_6)
        failed(y_17) -> failed10(y_17)
    }
made3(z_7: Node):
    park z_5 {
        resume(v_15) -> woke4(v_15),
        stop(why_16) -> stopped9(why_16)
    }
woke4(z_8: int):
    ask use(z_7) @task#func_5 {
        used(y_9) -> used5(y_9)
        failed(y_12) -> failed8(y_12)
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
    end ok(t_11) hand(o_0)
failed8(z_13: Fault):
    end fault(z_13) hand(o_0, z_3, z_7)
stopped9(z_14: Reason):
    end stop(z_14) hand(o_0, z_3, z_7)
failed10(z_18: Fault):
    end fault(z_18) hand(o_0, z_3)
failed11(z_20: Fault):
    end fault(z_20) hand(o_0)
}
