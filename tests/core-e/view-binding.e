type Object = class
type Node = class extends Object
type script.Base = class extends Node bound
type script.Leaf = class extends script.Base bound
contract views(script.Leaf) -> (script.Base, Node) { ok }

views(x: script.Leaf) -> (script.Base, Node) {
    return(op[view script.Base](x) @views#func_1, op[view Node](x) @views#func_2)
}
