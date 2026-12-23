type Node = class
type Pair = (first: Node, count: int)
type Order = { Idle(), Give(Node, int) }
storage child(Node): Node
request release(Node) take [0] releases { reply() }
request drop_pair(Pair) take [0] releases { reply() }
request drop_order(Order) take [0] releases { reply() }
request use(Node) borrow [0] { done() }
request show(Node) borrow [0] yields { done() }
contract get(&Node, Node) -> (int) { ok }
block get none uses [n]
block get first uses [o, n] borrows [x slot]
block get second uses [x, old]
block get out uses [old]

get(&Node, Node) -> (int) {
start(o: &Node, n: Node):
    cur: Empty+&Node = load child(o)
    case cur {
        Empty() -> none()
        Full(x0) -> first(x0)
    }
none():
    ask release(n) @get#func_3 {
        reply() -> gone()
    }
first(x: &Node):
    old: Empty+Node = swap child(o, Full(n))
    jump second()
second():
    ask use(x) @get#func_2 {
        done() -> out()
    }
out():
    case old {
        Empty() -> gone()
        Full(z) -> free(z)
    }
free(y: Node):
    ask release(y) @get#func_4 {
        reply() -> gone()
    }
gone():
    end ok(1)
}
