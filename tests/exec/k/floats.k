type Option[T] = { None(), Some(T) }
type Speed = (x: float, y: float)
type Hit = { Miss(), At(Speed, float?), Id(int) }
request weigh(float, Hit) { weighed(float) }
contract pick(bool) -> (float) { ok }
contract pack(float) -> (Hit) { ok }
contract turn(int, Speed) -> (Speed) { ok }
contract most(Hit) -> (float) { ok }
contract asked(float) -> ((float, bool)) { ok }
block pick out1 uses [b_0]
block pick true2 uses [b_0]
block pick false3 uses [b_0]
block turn loop_2 uses [n_0, v_1]
block turn false4 uses [n_0, v_1, i_2, at_3]
block turn true5 uses [n_0, v_1, i_2, at_3]
block most out1 uses [h_0]
block most Miss2 uses [h_0]
block most At3 uses [h_0]
block most out4 uses [h_0, z_1, z_2]
block most None5 uses [h_0, z_1, z_2]
block most Some6 uses [h_0, z_1, z_2]
block most Id7 uses [h_0]
block asked weighed1 uses [x_0]

pick(bool) -> (float) {
start0(b_0: bool):
    case b_0 {
        true() -> true2()
        false() -> false3()
    }
out1(r_1: float):
    end ok(r_1)
true2():
    jump out1(0x3ff8000000000000)
false3():
    jump out1(0x8000000000000000)
}

pack(float) -> (Hit) {
start0(x_0: float):
    t_1: Speed = pure make(x_0, 0x7ff0000000000000)
    t_2: float? = pure make.Some(x_0)
    t_3: Hit = pure make.At(t_1, t_2)
    end ok(t_3)
}

turn(int, Speed) -> (Speed) {
start0(n_0: int, v_1: Speed):
    jump loop_2(0, v_1)
out1():
    jump out1()
loop_2(i_2: int, at_3: Speed):
    t_4: bool = pure ltInt(i_2, n_0)
    case t_4 {
        false() -> false4()
        true() -> true5()
    }
out3():
    jump out3()
false4():
    end ok(at_3)
true5():
    t_5: int = pure addInt(i_2, 1)
    f_6: float = pure field.y[Speed](at_3)
    f_7: float = pure field.x[Speed](at_3)
    t_8: Speed = pure make(f_6, f_7)
    jump loop_2(t_5, t_8)
}

most(Hit) -> (float) {
start0(h_0: Hit):
    case h_0 {
        Miss() -> Miss2()
        At(c_7, c_8) -> At3(c_7, c_8)
        Id(c_10) -> Id7(c_10)
    }
out1(r_11: float):
    end ok(r_11)
Miss2():
    jump out1(0x7ff8000000000000)
At3(z_1: Speed, z_2: float?):
    case z_2 {
        None() -> None5()
        Some(c_5) -> Some6(c_5)
    }
out4(r_6: float):
    jump out1(r_6)
None5():
    f_3: float = pure field.x[Speed](z_1)
    jump out4(f_3)
Some6(z_4: float):
    jump out4(z_4)
Id7(z_9: int):
    jump out1(0x0000000000000001)
}

asked(float) -> ((float, bool)) {
start0(x_0: float):
    t_1: Speed = pure make(x_0, x_0)
    t_2: float? = pure make.None()
    t_3: Hit = pure make.At(t_1, t_2)
    ask weigh(x_0, t_3) @asked#func_4 {
        weighed(y_4) -> weighed1(y_4)
    }
weighed1(z_5: float):
    t_6: (float, bool) = pure make(z_5, true)
    end ok(t_6)
}
