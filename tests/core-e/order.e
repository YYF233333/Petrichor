type Node = class
storage cell(int): int empty CellEmpty
request tick(int) { got(int) }
request pair(int) { got(int, int) }
request rt.fail.CellEmpty(Site) fails CellEmpty { failed(Fault) fault }
contract order(int) -> (int, bool) { ok fault }

order(k: int) -> (int, bool) {
    let (a, b) = op[ask pair](k) @order#func_1 in
    let (s) = op[addInt](op[ask tick](a) @order#func_2, op[mulInt](op[ask tick](b) @order#func_3, 2) @order#func_4) @order#func_5 in
    let (c) = op[load cell](k) @order#func_6 in
    let (old) = op[swapIn cell](k, s) @order#func_7 in
    return(s, op[ltInt](c, s) @order#func_8)
}
