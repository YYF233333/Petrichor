type Node = class
request release(Node) take [0] { reply() }
request make(int) { made(Node) give [0] failed(Fault) }
request consume(Node) take [0] { done() }
request wait(Node) { reply(Ticket[int]) }
contract f(int) -> (int) { ok fault }
release Node = release

f(k: int) -> (int) {
    join {
        done(n: Node) = return(k)
    } in
    scope s {
        let (x) = op[ask make](k) @L2_1_2 in
        jump done(x)
    }
}
