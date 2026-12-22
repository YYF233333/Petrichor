type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) }
request consume(Node) take [0] { done() }
request find(int) { found(Empty+Node) }
contract f(int) -> (int) { ok fault }
block f found1 uses [k_0, t_1]
block f out2 uses [k_0, t_1]
block f Empty3 uses [k_0, t_1]
block f Full4 uses [k_0, t_1]
block f rel5 uses [k_0, r_8]
block f rel6 uses [k_0]
block f rel7 uses [k_0]
block f rel8 uses [k_0, r_8]

f(int) -> (int) {
start0(k_0: int):
    t_1: Empty+Node = pure Empty()
    ask find(2) @f#func_2 {
        found(y_2) -> found1(y_2)
    }
found1(z_3: Empty+Node):
    case z_3 {
        Empty() -> Empty3()
        Full(c_7) -> Full4(c_7)
    }
out2(r_8: Empty+Node):
    case t_1 {
        Empty() -> rel5()
        Full(o_12) -> rel8(o_12)
    }
Empty3():
    t_4: Empty+Node = pure Empty()
    jump out2(t_4)
Full4(z_5: Node):
    t_6: Empty+Node = pure Full(z_5)
    jump out2(t_6)
rel5():
    case r_8 {
        Empty() -> rel6()
        Full(o_10) -> rel7(o_10)
    }
rel6():
    end ok(k_0)
rel7(o_9: Node):
    ask release(o_9) @ℓ {
        reply() -> rel6()
    }
rel8(o_11: Node):
    ask release(o_11) @ℓ {
        reply() -> rel5()
    }
}
