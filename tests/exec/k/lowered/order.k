type Node = class
storage cell(int): int
request tick(int) { got(int) }
request pair(int) { got(int, int) }
contract order(int) -> (int, bool) { ok }
block order got1 uses [k_0]
block order got2 uses [k_0, z_3, z_4]
block order got3 uses [k_0, z_3, z_4, z_6]
block order out4 uses [k_0, z_3, z_4, t_10]
block order Empty5 uses [k_0, z_3, z_4, t_10]
block order Full6 uses [k_0, z_3, z_4, t_10]

order(int) -> (int, bool) {
start0(k_0: int):
    ask pair(k_0) @L1_1_2 {
        got(y_1, y_2) -> got1(y_1, y_2)
    }
got1(z_3: int, z_4: int):
    ask tick(z_3) @L2_1_2 {
        got(y_5) -> got2(y_5)
    }
got2(z_6: int):
    ask tick(z_4) @L2_1_3 {
        got(y_7) -> got3(y_7)
    }
got3(z_8: int):
    t_9: int = pure mulInt(z_8, 2)
    t_10: int = pure addInt(z_6, t_9)
    t_11: Empty+int = load cell(k_0)
    case t_11 {
        Empty() -> Empty5()
        Full(c_13) -> Full6(c_13)
    }
out4(r_14: int):
    old_15: Empty+int = swap cell(k_0, Full(t_10))
    t_16: bool = pure ltInt(r_14, t_10)
    end ok(t_10, t_16)
Empty5():
    jump out4(0)
Full6(z_12: int):
    jump out4(z_12)
}
