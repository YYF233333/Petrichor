type Node = class
request release(Node) take [0] releases { reply() }
request two(int) { got(Node, Node) }
contract f(int) -> (int) { ok }

f(k: int) -> (int) {
    scope s {
        let (a, b) = op[ask two](k) @f#func_1 in
        values(k)
    }
}
