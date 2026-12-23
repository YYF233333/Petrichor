type Node = class
type Pair = (first: Node, count: int)
type Order = { Idle(), Give(Node, int) }
storage child(Node): Node
request release(Node) take [0] releases { reply() }
request drop_pair(Pair) take [0] releases { reply() }
request drop_order(Order) take [0] releases { reply() }
request use(Node) borrow [0] { done() }
request show(Node) borrow [0] yields { done() }
contract get(Order) -> (int) { ok }
block get part uses [o] borrows [x of o]
block get after uses [x]
block get drop uses [o]

get(Order) -> (int) {
start(o: Order):
    b: &Order = pure borrow(o)
    case b {
        Idle() -> drop()
        Give(x0, n0) -> part(x0)
    }
part(x: &Node):
    ask drop_order(o) @get#func_1 {
        reply() -> after()
    }
after():
    ask use(x) @get#func_2 {
        done() -> out()
    }
drop():
    ask drop_order(o) @get#func_3 {
        reply() -> out()
    }
out():
    end ok(1)
}
