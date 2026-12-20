type Node = class
contract quot7(int) -> (int) { ok fault }
block quot7 run1 uses [a_0, s_2] facts [divisorOk(d_1)]

quot7(int) -> (int) {
start0(a_0: int):
    s_2: int = pure divInt(a_0, 7)
    jump run1(7)
run1(d_1: int):
    t_3: int = pure divInt(s_2, d_1)
    end ok(t_3)
}
