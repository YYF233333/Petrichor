type Side = enum { LEFT = 0, RIGHT = 5 }
contract f(bool) -> (Side) { ok }
block f out1 uses [b_0]
block f true2 uses [b_0]
block f false3 uses [b_0]

f(bool) -> (Side) {
start0(b_0: bool):
    case b_0 {
        true() -> true2()
        false() -> false3()
    }
out1(r_3: Side):
    end ok(r_3)
true2():
    t_1: Side = pure make.LEFT()
    jump out1(t_1)
false3():
    t_2: Side = pure make.RIGHT()
    jump out1(t_2)
}
