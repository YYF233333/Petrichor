contract f(int) -> ((int, int)) { ok }

f(int) -> ((int, int)) {
start0(x_0: int):
    t_1: (int, int) = pure make(x_0, x_0)
    end ok(t_1)
}
