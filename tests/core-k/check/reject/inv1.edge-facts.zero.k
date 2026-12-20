type Node = class
contract quot0(int) -> (int) { ok fault }
block quot0 run1 uses [a_0] facts [divisorOk(d_1)]

quot0(int) -> (int) {
start0(a_0: int):
    jump run1(0)
run1(d_1: int):
    t_2: int = pure divInt(a_0, d_1)
    end ok(t_2)
}
