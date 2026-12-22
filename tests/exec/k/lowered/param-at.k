type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) }
contract f(int) -> (int) { ok fault }
block f made1 uses [k_0]
block f d_3 uses [k_0]
block f used4 uses [k_0, n_3]
block f rel5 uses [k_0]

f(int) -> (int) {
start0(k_0: int):
    ask make(1) @f#func_1 {
        made(y_1) -> made1(y_1)
        failed(y_6) -> failed6(y_6)
    }
made1(z_2: Node):
    jump d_3(z_2)
out2():
    jump out2()
d_3(n_3: Node):
    ask use(n_3) @f#func_2 {
        used(y_4) -> used4(y_4)
    }
used4(z_5: int):
    ask release(n_3) @ℓ {
        reply() -> rel5()
    }
rel5():
    end ok(k_0)
failed6(z_7: Fault):
    end fault(z_7)
}
