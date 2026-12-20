type Node = class
contract quot0(int) -> (int) { ok fault }

quot0(int) -> (int) {
start0(a_0: int):
    t_1: int = pure divInt(a_0, 0)
    end ok(t_1)
}
