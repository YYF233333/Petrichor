contract f((int, int)) -> (int) { ok }

f((int, int)) -> (int) {
start0(p_0: (int, int)):
    f_1: int = pure field._0[(int, int)](p_0)
    end ok(f_1)
}
