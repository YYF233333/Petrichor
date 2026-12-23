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
block get first borrows [x slot]
block get late uses [old]

get(&Node) -> (int) {
start(o: &Node):
    cur: Empty+&Node = load child(o)
    case cur {
        Empty() -> out()
        Full(x0) -> first(x0)
    }
first(x: &Node):
    old: Empty+Node = swap child(x, Empty)
    ask use(x) @get#func_1 {
        done() -> late()
    }
late():
    case old {
        Empty() -> out()
        Full(n0) -> gone(n0)
    }
gone(n: Node):
    ask release(n) @get#func_2 {
        reply() -> out()
    }
out():
    end ok(1)
}
