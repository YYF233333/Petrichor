type Node = class
request release(Node) take [0] releases { reply() }
request find(int) { found(Empty+Node) }
contract seek(int) -> (int) { ok }
block seek loop uses [k]
block seek more uses [k, i, t]
block seek got uses [k, i, t]
block seek drop uses [k, i, g]
block seek next uses [k, i, g]
block seek done uses [i, t]
block seek fin uses [i]
block seek out uses [i]

seek(int) -> (int) {
start(k: int):
    u: Empty+Node = pure Empty()
    jump loop(u, 0)
loop(t: Empty+Node, i: int):
    lt: bool = pure ltInt(i, k)
    case lt {
        false() -> done()
        true() -> more()
    }
more():
    ask find(i) @seek#func_1 {
        found(f) -> got(f)
    }
got(g: Empty+Node):
    case t {
        Empty() -> next()
        Full(o1) -> drop(o1)
    }
drop(o: Node):
    ask release(o) @seek#func_2 {
        reply() -> next()
    }
next():
    i1: int = pure addInt(i, 1)
    jump loop(g, i1)
done():
    case t {
        Empty() -> out()
        Full(o3) -> fin(o3)
    }
fin(o2: Node):
    ask release(o2) @seek#func_3 {
        reply() -> out()
    }
out():
    end ok(i)
}
