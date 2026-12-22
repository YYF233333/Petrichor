type Node = class
request release(Node) take [0] releases { reply() }
request use(Node, Empty+Node) borrow [0, 1] { used() }
contract f(Node) -> () { ok }

f(x: Node) -> () {
    op[ask use](x, join {
        d() = op[Full[Node]](x) @f#func_1
    } in
    jump d()) @f#func_2
}
