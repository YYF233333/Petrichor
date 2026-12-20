type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) }
request failDiv(Site) fails IntDivByZero { failed(Fault) fault }
contract quot(int, int) -> (int) { ok fault }
contract quot7(int) -> (int) { ok fault }
contract quot0(int) -> (int) { ok fault }
block quot made1 uses [a_0, b_1]
block quot rel2 uses [t_4]
block quot ok3 uses [a_0, b_1, z_3] facts [divisorOk(b_1)]
block quot bad4 uses [a_0, b_1, z_3]
block quot failed5 uses [z_3]
block quot rel6 uses [z_6]
block quot0 ok1 uses [a_0] facts [divisorOk(0)]
block quot0 bad2 uses [a_0]

quot(int, int) -> (int) {
start0(a_0: int, b_1: int):
    ask make(1) @L1_1_9 {
        made(y_2) -> made1(y_2)
    }
made1(z_3: Node):
    ok_7: bool = pure divisorOk(b_1)
    case ok_7 {
        false() -> bad4()
        true() -> ok3()
    }
rel2():
    end ok(t_4)
ok3():
    t_4: int = pure divInt(a_0, b_1)
    ask release(z_3) @ℓ {
        reply() -> rel2()
    }
bad4():
    ask failDiv(L2_8_13) @L2_8_13 {
        failed(y_5) -> failed5(y_5)
    }
failed5(z_6: Fault):
    ask release(z_3) @ℓ {
        reply() -> rel6()
    }
rel6():
    end fault(z_6)
}

quot7(int) -> (int) {
start0(a_0: int):
    t_1: int = pure divInt(a_0, 7)
    end ok(t_1)
}

quot0(int) -> (int) {
start0(a_0: int):
    ok_4: bool = pure divisorOk(0)
    case ok_4 {
        false() -> bad2()
        true() -> ok1()
    }
ok1():
    t_1: int = pure divInt(a_0, 0)
    end ok(t_1)
bad2():
    ask failDiv(L8_12_17) @L8_12_17 {
        failed(y_2) -> failed3(y_2)
    }
failed3(z_3: Fault):
    end fault(z_3)
}
