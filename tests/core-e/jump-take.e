type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request consume(Node) take [0] { done() }
request wait(Node) borrow [0] { reply(Ticket[int]) }
contract f(int) -> (int) { ok fault }

f(k: int) -> (int) {
    join {
        done(n: Node) = return(k)
    } in
    scope s {
        let (x) = op[ask make](k) @f#func_1 in
        jump done(x)
    }
}
