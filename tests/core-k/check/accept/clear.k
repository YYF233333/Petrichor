type Node = class
storage child(Node): Node
request release(Node) take [0] yields releases { reply() }
contract clear(Node) -> (bool) { ok }
block clear drop uses [o]
block clear done uses [o]
block clear out uses [had]

clear(Node) -> (bool) {
start(o: Node):
    none: Empty+int = pure Empty()
    one: Empty+int = pure Full(1)
    old: Empty+Node = swap child(o, Empty)
    case old {
        Empty() -> done(false)
        Full(x0) -> drop(x0)
    }
drop(x: Node):
    ask release(x) @L1_1_2 {
        reply() -> done(true)
    }
done(had: bool):
    ask release(o) @L2_1_2 {
        reply() -> out()
    }
out():
    end ok(had)
}
