type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] }
contract f(int) -> (int) { ok }
block f got uses [k] holds [g]
block f out uses [k]

f(int) -> (int) {
start(k: int):
    ask make(k) @L1_1_2 {
        made(m) -> got(m)
    }
got(g: Node):
    w: Empty+Node = pure Full(g)
    ask release(g) @L2_1_2 {
        reply() -> out()
    }
out():
    end ok(k)
}
