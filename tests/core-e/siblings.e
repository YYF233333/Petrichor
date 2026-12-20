type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
contract ping(int) -> (int) { ok fault }

ping(k: int) -> (int) {
    let (a0) = op[ask make](1) @L1_1_9 in
    let (c) = op[ask make](2) @L2_1_9 in
    join {
        even(a: Node held at a0, i: int) = case op[ltInt](i, k) @L4_1_9 {
            false() -> return(i)
            true() -> jump odd(a, op[addInt](i, 1) @L5_1_9)
        }
        odd(a: Node held at a0, j: int) = jump even(replace(a, op[ask make](op[addInt](j, 10) @L7_1_9) @L7_1_5), op[addInt](j, 1) @L7_1_7)
    } in
    jump even(a0, 0)
}
