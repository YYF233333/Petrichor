type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) }
contract keep(Node, int) -> (int) final { ok }
block keep got uses [o, k]

keep(Node, int) -> (int) {
start(o: Node, k: int):
    ask make(k) @keep#func_1 {
        made(m) -> got(m)
    }
got(n: Node):
    end ok(k) hand(n, o)
}
