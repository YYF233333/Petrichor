type Node = class
request release(Node) take [0] { reply() }
request two(int) { got(Node, Node) give [1, 0] }
contract f(int) -> (int) { ok }
release Node = release

f(k: int) -> (int) {
    scope s {
        let (a, b) = op[ask two](k) @L1_1_2 in
        values(k)
    }
}
