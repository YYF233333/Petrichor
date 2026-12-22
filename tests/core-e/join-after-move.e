type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request consume(Node) take [0] { done() }
contract f(int) -> (int) { ok fault }

f(k: int) -> (int) {
    let (a) = op[ask make](k) @f#func_1 in
    join {
        outer() = return(k)
    } in
    seq(
        op[ask consume](a) @f#func_2,
        join {
            inner() = return(k)
        } in
        jump inner()
    )
}
