type Node = class
request release(Node) take [0] { reply() }
request make(int) { made(Node) give [0] failed(Fault) }
request consume(Node) take [0] { done() }
request wait(Node) { reply(Ticket[int]) }
contract f(Node) -> (int) { ok stop }
release Node = release

f(o: Node) -> (int) {
    let (t) = op[ask wait](o) @L1_1_2 in
    await(t) @L2_1_2
}
