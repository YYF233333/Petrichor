type Node = class
storage cell(Node): int
storage cell[int](Node): int
contract f(&Node) -> (int) { ok }

f(&Node) -> (int) {
start(o: &Node):
    x: Empty+int = load cell[Node](o)
    case x {
        Empty() -> none()
        Full(y) -> got(y)
    }
none():
    end ok(0)
got(n: int):
    end ok(n)
}
