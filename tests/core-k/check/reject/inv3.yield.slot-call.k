type Node = class
type Pair = (first: Node, count: int)
type Order = { Idle(), Give(Node, int) }
storage child(Node): Node
request release(Node) take [0] releases { reply() }
request drop_pair(Pair) take [0] releases { reply() }
request drop_order(Order) take [0] releases { reply() }
request use(Node) borrow [0] { done() }
request show(Node) borrow [0] yields { done() }
contract get(&Node) -> (int) { ok }
contract keep(&Node) -> (int) { ok }
block get first borrows [x slot]

get(&Node) -> (int) {
start(o: &Node):
    cur: Empty+&Node = load child(o)
    case cur {
        Empty() -> out()
        Full(x0) -> first(x0)
    }
first(x: &Node):
    call keep(x) @get#func_1 {
        ok(n) -> given(n)
    }
given(m: int):
    end ok(m)
out():
    end ok(1)
}

keep(&Node) -> (int) {
start(x: &Node):
    end ok(1)
}
