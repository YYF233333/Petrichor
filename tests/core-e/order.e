type Node = class
storage cell(int): int
request tick(int) { got(int) }
request pair(int) { got(int, int) }
contract order(int) -> (int, bool) { ok }

order(k: int) -> (int, bool) {
    let (a, b) = op[ask pair](k) @L1_1_2 in
    let (s) = op[addInt](op[ask tick](a) @L2_1_2, op[mulInt](op[ask tick](b) @L2_1_3, 2) @L2_1_4) @L2_1_5 in
    let (c) = case op[load cell](k) @L3_1_2 {
        Empty() -> 0
        Full(v) -> v
    } in
    let (old) = op[swapIn cell](k, s) @L4_1_2 in
    return(s, op[ltInt](c, s) @L5_1_2)
}
