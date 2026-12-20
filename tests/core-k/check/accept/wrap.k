type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] }
contract seek(int) -> (int) { ok }
block seek loop uses [k] holds [t]
block seek more uses [k, i, t] holds [t]
block seek got uses [k, i, t] holds [t, g]
block seek drop uses [k, i, w] holds [o, w]
block seek next uses [k, i, w] holds [w]
block seek done uses [i, t] holds [t]
block seek fin uses [i] holds [o2]
block seek out uses [i]

seek(int) -> (int) {
start(k: int):
    u: Empty+Node = hold Empty
    jump loop(u, 0)
loop(t: Empty+Node, i: int):
    lt: bool = pure ltInt(i, k)
    case lt {
        false() -> done()
        true() -> more()
    }
more():
    ask make(i) @L1_1_2 {
        made(m) -> got(m)
    }
got(g: Node):
    w: Empty+Node = pure Full(g)
    case t {
        Empty() -> next()
        Full(o1) -> drop(o1)
    }
drop(o: Node):
    ask release(o) @L2_1_2 {
        reply() -> next()
    }
next():
    i1: int = pure addInt(i, 1)
    jump loop(w, i1)
done():
    case t {
        Empty() -> out()
        Full(o3) -> fin(o3)
    }
fin(o2: Node):
    ask release(o2) @L3_1_2 {
        reply() -> out()
    }
out():
    end ok(i)
}
