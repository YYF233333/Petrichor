type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
contract spin(int) -> (int) { ok fault }

spin(k: int) -> (int) {
    let (a0) = op[ask make](1) @spin#func_1 in
    join {
        done(n: int) = return(n)
        loop(a: Node at a0, i: int) = case op[ltInt](i, k) @spin#func_2 {
            false() -> jump done(i)
            true() -> jump loop(replace(a, op[ask make](i) @spin#func_3), op[addInt](i, 1) @spin#func_4)
        }
    } in
    jump loop(a0, 0)
}
