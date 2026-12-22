type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request consume(Node) take [0] { done() }
contract f(bool) -> (int) { ok fault }
block f made1 uses [c_0]
block f out2 uses [c_0]
block f false3 uses [c_0, z_2]
block f done4 uses [c_0]
block f true5 uses [c_0, z_2]
block f done6 uses [c_0]

f(bool) -> (int) {
start0(c_0: bool):
    ask make(1) @f#func_1 {
        made(y_1) -> made1(y_1)
        failed(y_4) -> failed7(y_4)
    }
made1(z_2: Node):
    case c_0 {
        false() -> false3()
        true() -> true5()
    }
out2(r_3: int):
    end ok(r_3)
false3():
    ask consume(z_2) @f#func_2 {
        done() -> done4()
    }
done4():
    jump out2(1)
true5():
    ask consume(z_2) @f#func_3 {
        done() -> done6()
    }
done6():
    jump out2(2)
failed7(z_5: Fault):
    end fault(z_5)
}
