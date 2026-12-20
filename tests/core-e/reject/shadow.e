type Node = class
request release(Node) take [0] { reply() }
request make(int) { made(Node) give [0] failed(Fault) }
request consume(Node) take [0] { done() }
request wait(Node) { reply(Ticket[int]) }
contract f(int) -> (int) { ok }
release Node = release

f(k: int) -> (int) {
    let (k) = op[addInt](k, 1) @L1_1_2 in
    return(k)
}
