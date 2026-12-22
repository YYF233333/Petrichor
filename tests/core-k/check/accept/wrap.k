type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) }
contract seek(int) -> (int) { ok }
block seek loop uses [k]
block seek more uses [k, i, t]
block seek got uses [k, i, t]
block seek drop uses [k, i, w]
block seek next uses [k, i, w]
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
    ask make(i) @seek#func_1 {
        made(m) -> got(m)
    }
got(g: Node):
    w: Empty+Node = pure Full(g)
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
    jump loop(w, i1)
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
