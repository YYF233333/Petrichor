contract f((int, int)) -> (int) { ok }
block f out1 uses [p_0]
block f fields2 uses [p_0]

f((int, int)) -> (int) {
start0(p_0: (int, int)):
    case p_0 {
        fields(c_4, c_5) -> fields2(c_4, c_5)
    }
out1(r_6: int):
    end ok(r_6)
fields2(z_1: int, z_2: int):
    t_3: int = pure addInt(z_1, z_2)
    jump out1(t_3)
}
