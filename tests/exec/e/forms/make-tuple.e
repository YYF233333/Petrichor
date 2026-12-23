contract f(int) -> ((int, int)) { ok }

f(x: int) -> ((int, int)) {
    op[make (int, int)](x, x) @f#func_1
}
