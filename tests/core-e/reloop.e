type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
contract spin(int) -> (int) { ok fault }

spin(k: int) -> (int) {
    let (a0) = op[ask make](1) @L1_1_9 in
    let (b) = op[ask make](2) @L2_1_9 in
    join {
        done(a: Node held at a0, n: int) = return(n)
        loop(a: Node held at a0, i: int) = case op[ltInt](i, k) @L4_1_9 {
            false() -> jump done(a, i)
            true() -> jump loop(replace(a, op[ask make](op[addInt](i, 10) @L5_1_9) @L5_1_5), op[addInt](i, 1) @L6_1_9)
        }
    } in
    jump loop(a0, 0)
}
