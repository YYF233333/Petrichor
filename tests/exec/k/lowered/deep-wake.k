type Node = class
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request wait(Node) borrow [0] { reply(Ticket[int]) }
request note(int) { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract step(int) -> (int) delta 1 { ok fault }
contract body(Node, int) -> (Node) ctx run final { ok fault stop }
block body made1 uses [o_0, k_1]
block body reply2 uses [o_0, k_1, z_3]
block body woke3 uses [o_0, k_1, z_3, z_5]
block body done4 uses [o_0, k_1, z_3, z_5, z_6]
block body ok5 uses [o_0, k_1, z_3, z_5, z_6]
block body fault6 uses [o_0, z_3]
block body bad7 uses [o_0, k_1, z_3, z_5, z_6]
block body failed8 uses [o_0, z_3]
block body ok9 uses [o_0, k_1, z_3, z_5, z_6] facts [depthOk(@rt.depth())]
block body stopped10 uses [o_0, z_3]
block body deep11 uses [o_0, k_1, z_3, z_5]
block body failed12 uses [o_0, z_3]
block body failed13 uses [o_0]

step(int) -> (int) {
start0(n_0: int):
    end ok(n_0)
}

body(Node, int) -> (Node) {
start0(o_0: Node, k_1: int):
    ask make(k_1) @body#func_1 {
        made(y_2) -> made1(y_2)
        failed(y_19) -> failed13(y_19)
    }
made1(z_3: Node):
    ask wait(z_3) @body#func_2 {
        reply(y_4) -> reply2(y_4)
    }
reply2(z_5: Ticket[int]):
    park z_5 {
        resume(v_17) -> woke3(v_17),
        stop(why_18) -> stopped10(why_18),
        deep -> deep11()
    }
woke3(z_6: int):
    ask note(z_6) @body#func_4 {
        done() -> done4()
    }
done4():
    ok_13: bool = check depthOk(@rt.depth())
    case ok_13 {
        false() -> bad7()
        true() -> ok9()
    }
ok5(z_8: int):
    end ok(z_3) hand(o_0)
fault6(z_10: Fault):
    end fault(z_10) hand(o_0, z_3)
bad7():
    ask rt.fail.CallDepth(body#func_5) @body#func_5 {
        failed(y_11) -> failed8(y_11)
    }
failed8(z_12: Fault):
    end fault(z_12) hand(o_0, z_3)
ok9():
    call step(z_6) @body#func_5 {
        ok(y_7) -> ok5(y_7)
        fault(y_9) -> fault6(y_9)
    }
stopped10(z_14: Reason):
    end stop(z_14) hand(o_0, z_3)
deep11():
    ask rt.fail.CallDepth(body#func_3) @body#func_3 {
        failed(y_15) -> failed12(y_15)
    }
failed12(z_16: Fault):
    end fault(z_16) hand(o_0, z_3)
failed13(z_20: Fault):
    end fault(z_20) hand(o_0)
}
