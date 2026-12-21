type Node = class
request release(Node) take [0] releases { reply() }
contract g(Node, Node) -> (int) { ok fault }
block g rel1 uses [a_0]

g(Node, Node) -> (int) {
start0(a_0: Node, b_1: Node):
    ask release(b_1) @ℓ {
        reply() -> rel1()
    }
rel1():
    ask release(a_0) @ℓ {
        reply() -> rel2()
    }
rel2():
    end ok(1)
}
