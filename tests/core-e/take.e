type Node = class
request release(Node) take [0] releases { reply() }
contract g(Node, Node) -> (int) take [1, 0] { ok fault }

g(a: Node, b: Node) -> (int) {
    return(1)
}
