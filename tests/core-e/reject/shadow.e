type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request consume(Node) take [0] { done() }
request wait(Node) borrow [0] { reply(Ticket[int]) }
contract f(int) -> (int) { ok }

f(k: int) -> (int) {
    let (k) = op[addInt](k, 1) @f#func_1 in
    return(k)
}
