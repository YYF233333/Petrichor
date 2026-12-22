type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
contract spin(int) -> (int) { ok fault }

spin(k: int) -> (int) {
    let (a0) = op[ask make](1) @spin#func_1 in
    let (b) = op[ask make](2) @spin#func_2 in
    join {
        done(a: Node at a0, n: int) = return(n)
        loop(a: Node at a0, i: int) = case op[ltInt](i, k) @spin#func_3 {
            false() -> jump done(a, i)
            true() -> jump loop(replace(a, op[ask make](op[addInt](i, 10) @spin#func_4) @spin#func_5), op[addInt](i, 1) @spin#func_6)
        }
    } in
    jump loop(a0, 0)
}
