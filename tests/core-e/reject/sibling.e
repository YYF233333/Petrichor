type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] failed(Fault) fault }
contract spin(int) -> (int) { ok fault }

spin(k: int) -> (int) {
    let (a0) = op[ask make](1) @L1_1_9 in
    join {
        done(n: int) = return(n)
        loop(a: Node held at a0, i: int) = case op[ltInt](i, k) @L4_1_9 {
            false() -> jump done(i)
            true() -> jump loop(replace(a, op[ask make](i) @L5_1_5), op[addInt](i, 1) @L5_1_9)
        }
    } in
    jump loop(a0, 0)
}
