type Node = class
type Pair = (first: Node, count: int)
type Order = { Idle(), Give(Node, int) }
storage child(Node): Node
request release(Node) take [0] releases { reply() }
request drop_pair(Pair) take [0] releases { reply() }
request drop_order(Order) take [0] releases { reply() }
request use(Node) borrow [0] { done() }
request show(Node) borrow [0] yields { done() }
contract get(&Order) -> (int) { ok }

get(&Order) -> (int) {
start(o: &Order):
    case o {
        Idle() -> out()
        Give(x0, n0) -> part(x0)
    }
part(x: &Node):
    ask show(x) @get#func_1 {
        done() -> again(x)
    }
again(y: &Node):
    ask show(y) @get#func_2 {
        done() -> out()
    }
out():
    end ok(1)
}
