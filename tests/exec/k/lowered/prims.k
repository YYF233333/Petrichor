request rt.fail.IntDivByZero(Site) fails IntDivByZero { failed(Fault) fault }
contract prims(int, int, bool) -> (int, bool) { ok fault }
block prims bad1 uses [a_0, b_1, p_2]
block prims ok3 uses [a_0, b_1, p_2] facts [divisorOk(b_1)]

prims(int, int, bool) -> (int, bool) {
start0(a_0: int, b_1: int, p_2: bool):
    ok_8: bool = check divisorOk(b_1)
    case ok_8 {
        false() -> bad1()
        true() -> ok3()
    }
bad1():
    ask rt.fail.IntDivByZero(prims#func_1) @prims#func_1 {
        failed(y_6) -> failed2(y_6)
    }
failed2(z_7: Fault):
    end fault(z_7)
ok3():
    t_3: int = pure modInt(a_0, b_1)
    t_4: bool = pure eqBool(p_2, true)
    t_5: bool = pure notBool(t_4)
    end ok(t_3, t_5)
}
