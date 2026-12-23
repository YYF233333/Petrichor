type Node = class
type Pair = (first: Node, count: int)
type Order = { Idle(), Give(Node, int) }
storage child(Node): Node
request release(Node) take [0] releases { reply() }
request drop_pair(Pair) take [0] releases { reply() }
request drop_order(Order) take [0] releases { reply() }
request use(Node) borrow [0] { done() }
request show(Node) borrow [0] yields { done() }
contract get(Pair) -> (int) { ok }
block get after uses [x]

get(Pair) -> (int) {
start(p: Pair):
    x: &Node = pure field.first[Pair](p)
    ask drop_pair(p) @get#func_1 {
        reply() -> after()
    }
after():
    ask use(x) @get#func_2 {
        done() -> out()
    }
out():
    end ok(1)
}
