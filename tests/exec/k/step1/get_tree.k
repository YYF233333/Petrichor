type Node = class
type SceneTree = class
storage rt.object_alive(Node): bool ro shared
request failFreed(Site) fails ObjectFreed { failed(Fault) fault }
request engine.call(Node) yields { ok(SceneTree) null(Fault) fault }
contract tree_of(Ctx, Node) -> (SceneTree) ctx sync final { ok fault }
block tree_of check uses [self]
block tree_of call uses [self]

tree_of(Ctx, Node) -> (SceneTree) {
start(c: Ctx, self: Node):
    alive: Empty+bool = load rt.object_alive(self)
    case alive {
        Empty() -> gone()
        Full(a) -> check(a)
    }
check(a1: bool):
    case a1 {
        true() -> call()
        false() -> gone()
    }
call():
    ask engine.call[Node, get_tree, h2958820483](self) @L3_12_22 {
        ok(t) -> done(t)
        null(e) -> failed(e)
    }
done(t1: SceneTree):
    end ok(t1)
gone():
    ask failFreed(L3_12_22) @L3_12_22 {
        failed(e2) -> failed(e2)
    }
failed(f: Fault):
    end fault(f)
}
