type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request consume(Node) take [0] { done() }
request wait(Node) borrow [0] { reply(Ticket[int]) }
contract f(&Node) -> (int) { ok stop }

f(o: &Node) -> (int) {
    let (t) = op[ask wait](o) @f#func_1 in
    await(t) @f#func_2
}
