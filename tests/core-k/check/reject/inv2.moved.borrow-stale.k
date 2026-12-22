type Node = class
storage child(Node): Node
request release(Node) take [0] releases { reply() }
request use(Node) borrow [0] { done() }
contract get(&Node) -> (int) { ok }
block get part uses [old] borrows [z slot]
block get late uses [old]

get(&Node) -> (int) {
start(o: &Node):
    cur: Empty+&Node = load child(o)
    old: Empty+Node = swap child(o, Empty)
    b: &Empty+&Node = pure borrow(cur)
    case b {
        Empty() -> late()
        Full(x0) -> part(x0)
    }
part(z: &Node):
    ask use(z) @get#func_1 {
        done() -> late()
    }
late():
    case old {
        Empty() -> out()
        Full(n0) -> last(n0)
    }
last(n: Node):
    ask release(n) @get#func_2 {
        reply() -> out()
    }
out():
    end ok(1)
}
