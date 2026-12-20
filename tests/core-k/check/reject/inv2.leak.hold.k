type Node = class
request release(Node) take [0] releases { reply() }
contract keep(int) -> (int) { ok }

keep(int) -> (int) {
start(k: int):
    u: Empty+Node = pure Empty()
    end ok(k)
}
