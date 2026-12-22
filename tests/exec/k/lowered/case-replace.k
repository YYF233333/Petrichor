type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) }
request consume(Node) take [0] { done() }
request find(int) { found(Empty+Node) }
contract f(int) -> (int) { ok fault }
block f made1 uses [k_0]
block f found2 uses [k_0, z_2]
block f Empty4 uses [k_0, z_2]
block f rel5 uses [k_0]
block f Full6 uses [k_0, z_2]
block f rel7 uses [k_0, z_5]
block f rel8 uses [k_0]

f(int) -> (int) {
start0(k_0: int):
    ask make(1) @f#func_1 {
        made(y_1) -> made1(y_1)
        failed(y_7) -> failed9(y_7)
    }
made1(z_2: Node):
    ask find(2) @f#func_2 {
        found(y_3) -> found2(y_3)
    }
found2(z_4: Empty+Node):
    case z_4 {
        Empty() -> Empty4()
        Full(c_6) -> Full6(c_6)
    }
out3():
    jump out3()
Empty4():
    ask release(z_2) @ℓ {
        reply() -> rel5()
    }
rel5():
    end ok(k_0)
Full6(z_5: Node):
    ask release(z_2) @ℓ {
        reply() -> rel7()
    }
rel7():
    ask release(z_5) @ℓ {
        reply() -> rel8()
    }
rel8():
    end ok(k_0)
failed9(z_8: Fault):
    end fault(z_8)
}
