type Tree = { Leaf(), Node(Tree, Tree) }
contract f() -> () { ok }

f() -> () {
start():
    x: Tree = pure make.Leaf()
    end ok()
}
