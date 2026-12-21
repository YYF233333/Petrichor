type Object = class
type Node = class extends Object
type script.Base = class extends Node bound
type script.Leaf = class extends script.Base bound
contract views(script.Leaf) -> (script.Base, Node) { ok }

views(x: script.Leaf) -> (script.Base, Node) {
    return(op[view script.Base](x) @L1_1_2, op[view Node](x) @L1_3_4)
}
