type Node = class
request release(Node) take [0] releases { reply() }
request use(Node, Empty+Node) borrow [0, 1] { used() }
contract f(Node) -> () { ok }

f(x: Node) -> () {
    op[ask use](x, op[Full[Node]](x) @L1_1_1) @L2_1_1
}
