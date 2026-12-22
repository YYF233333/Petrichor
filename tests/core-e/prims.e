request rt.fail.IntDivByZero(Site) fails IntDivByZero { failed(Fault) fault }
contract prims(int, int, bool) -> (int, bool) { ok fault }

prims(a: int, b: int, p: bool) -> (int, bool) {
    return(op[modInt](a, b) @prims#func_1, op[notBool](op[eqBool](p, true) @prims#func_2) @prims#func_3)
}
