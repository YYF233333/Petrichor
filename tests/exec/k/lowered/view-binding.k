type Object = class
type Node = class extends Object
type script.Base = class extends Node bound
type script.Leaf = class extends script.Base bound
contract views(script.Leaf) -> (script.Base, Node) { ok }

views(script.Leaf) -> (script.Base, Node) {
start0(x_0: script.Leaf):
    t_1: script.Base = pure view(x_0)
    t_2: Node = pure view(x_0)
    end ok(t_1, t_2)
}
