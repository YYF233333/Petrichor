type Node = class
request make(int) { made(Node) give [0] }
contract keep(Node, int) -> (int) final take [0] { ok }
block keep start holds [o]
block keep got uses [o, k] holds [o, n]

keep(Node, int) -> (int) {
start(o: Node, k: int):
    ask make(k) @L1_1_2 {
        made(m) -> got(m)
    }
got(n: Node):
    end ok(k) hand(n, o)
}
