request rt.fail.IntDivByZero(Site) fails IntDivByZero { failed(Fault) fault }
contract prims(int, int, bool) -> (int, bool) { ok fault }
block prims ok1 uses [a_0, b_1, p_2] facts [divisorOk(b_1)]
block prims bad2 uses [a_0, b_1, p_2]

prims(int, int, bool) -> (int, bool) {
start0(a_0: int, b_1: int, p_2: bool):
    ok_8: bool = pure divisorOk(b_1)
    case ok_8 {
        false() -> bad2()
        true() -> ok1()
    }
ok1():
    t_3: int = pure modInt(a_0, b_1)
    t_4: bool = pure eqBool(p_2, true)
    t_5: bool = pure notBool(t_4)
    end ok(t_3, t_5)
bad2():
    ask rt.fail.IntDivByZero(L1_1_2) @L1_1_2 {
        failed(y_6) -> failed3(y_6)
    }
failed3(z_7: Fault):
    end fault(z_7)
}
