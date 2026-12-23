contract f((int, int)) -> (int) { ok }

f(p: (int, int)) -> (int) {
    op[field (int, int) _0](p) @f#func_1
}
