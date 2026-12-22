type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request consume(Node) take [0] { done() }
request wait(Node) borrow [0] { reply(Ticket[int]) }
contract f(int) -> (int) { ok fault }
block f done_2 uses [k_0]
block f rel3 uses [k_0]
block f made4 uses [k_0]

f(int) -> (int) {
start0(k_0: int):
    ask make(k_0) @f#func_1 {
        made(y_2) -> made4(y_2)
        failed(y_4) -> failed5(y_4)
    }
out1():
    jump out1()
done_2(n_1: Node):
    ask release(n_1) @ℓ {
        reply() -> rel3()
    }
rel3():
    end ok(k_0)
made4(z_3: Node):
    jump done_2(z_3)
failed5(z_5: Fault):
    end fault(z_5)
}
