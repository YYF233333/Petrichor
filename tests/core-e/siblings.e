type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
contract ping(int) -> (int) { ok fault }

ping(k: int) -> (int) {
    let (a0) = op[ask make](1) @ping#func_1 in
    let (c) = op[ask make](2) @ping#func_2 in
    join {
        even(a: Node at a0, i: int) = case op[ltInt](i, k) @ping#func_3 {
            false() -> return(i)
            true() -> jump odd(a, op[addInt](i, 1) @ping#func_4)
        }
        odd(a: Node at a0, j: int) = jump even(replace(a, op[ask make](op[addInt](j, 10) @ping#func_5) @ping#func_6), op[addInt](j, 1) @ping#func_7)
    } in
    jump even(a0, 0)
}
