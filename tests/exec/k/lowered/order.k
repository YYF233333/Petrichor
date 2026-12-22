type Node = class
storage cell(int): int empty CellEmpty
request tick(int) { got(int) }
request pair(int) { got(int, int) }
request rt.fail.CellEmpty(Site) fails CellEmpty { failed(Fault) fault }
contract order(int) -> (int, bool) { ok fault }
block order got1 uses [k_0]
block order got2 uses [k_0, z_3, z_4]
block order got3 uses [k_0, z_3, z_4, z_6]
block order got4 uses [k_0, z_3, z_4, t_10]
block order bad5 uses [k_0, z_3, z_4, t_10]

order(int) -> (int, bool) {
start0(k_0: int):
    ask pair(k_0) @order#func_1 {
        got(y_1, y_2) -> got1(y_1, y_2)
    }
got1(z_3: int, z_4: int):
    ask tick(z_3) @order#func_2 {
        got(y_5) -> got2(y_5)
    }
got2(z_6: int):
    ask tick(z_4) @order#func_3 {
        got(y_7) -> got3(y_7)
    }
got3(z_8: int):
    t_9: int = pure mulInt(z_8, 2)
    t_10: int = pure addInt(z_6, t_9)
    t_11: Empty+int = load cell(k_0)
    case t_11 {
        Empty() -> bad5()
        Full(o_17) -> got4(o_17)
    }
got4(z_12: int):
    old_13: Empty+int = swap cell(k_0, Full(t_10))
    t_14: bool = pure ltInt(z_12, t_10)
    end ok(t_10, t_14)
bad5():
    ask rt.fail.CellEmpty(order#func_6) @order#func_6 {
        failed(y_15) -> failed6(y_15)
    }
failed6(z_16: Fault):
    end fault(z_16)
}
