request rt.fail.IntDivByZero(Site) fails IntDivByZero { failed(Fault) fault }
contract prims(int, int, bool) -> (int, bool) { ok fault }

prims(a: int, b: int, p: bool) -> (int, bool) {
    return(op[modInt](a, b) @L1_1_2, op[notBool](op[eqBool](p, true) @L1_3_4) @L1_3_5)
}
