type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) }
contract f(int) -> (int) { ok }
block f got uses [k]
block f out uses [k]

f(int) -> (int) {
start(k: int):
    ask make(k) @f#func_1 {
        made(m) -> got(m)
    }
got(g: Node):
    w: Empty+Node = pure Full(g)
    ask release(g) @f#func_2 {
        reply() -> out()
    }
out():
    end ok(k)
}
