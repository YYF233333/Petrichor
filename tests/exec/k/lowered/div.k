type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) }
request failDiv(Site) fails IntDivByZero { failed(Fault) fault }
contract quot(int, int) -> (int) { ok fault }
contract quot7(int) -> (int) { ok fault }
contract quot0(int) -> (int) { ok fault }
block quot made1 uses [a_0, b_1]
block quot rel2 uses [t_4]
block quot bad3 uses [a_0, b_1, z_3]
block quot failed4 uses [z_3]
block quot rel5 uses [z_6]
block quot ok6 uses [a_0, b_1, z_3] facts [divisorOk(b_1)]
block quot0 bad1 uses [a_0]
block quot0 ok3 uses [a_0] facts [divisorOk(0)]

quot(int, int) -> (int) {
start0(a_0: int, b_1: int):
    ask make(1) @quot#func_1 {
        made(y_2) -> made1(y_2)
    }
made1(z_3: Node):
    ok_7: bool = check divisorOk(b_1)
    case ok_7 {
        false() -> bad3()
        true() -> ok6()
    }
rel2():
    end ok(t_4)
bad3():
    ask failDiv(quot#func_2) @quot#func_2 {
        failed(y_5) -> failed4(y_5)
    }
failed4(z_6: Fault):
    ask release(z_3) @ℓ {
        reply() -> rel5()
    }
rel5():
    end fault(z_6)
ok6():
    t_4: int = pure divInt(a_0, b_1)
    ask release(z_3) @ℓ {
        reply() -> rel2()
    }
}

quot7(int) -> (int) {
start0(a_0: int):
    t_1: int = pure divInt(a_0, 7)
    end ok(t_1)
}

quot0(int) -> (int) {
start0(a_0: int):
    ok_4: bool = check divisorOk(0)
    case ok_4 {
        false() -> bad1()
        true() -> ok3()
    }
bad1():
    ask failDiv(quot0#func_1) @quot0#func_1 {
        failed(y_2) -> failed2(y_2)
    }
failed2(z_3: Fault):
    end fault(z_3)
ok3():
    t_1: int = pure divInt(a_0, 0)
    end ok(t_1)
}
