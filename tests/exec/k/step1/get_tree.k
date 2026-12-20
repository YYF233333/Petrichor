type Node = class
type SceneTree = class
type script.Probe = class extends Node
storage rt.object_alive(Node): bool ro shared
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request engine.call.Node.get_tree(Node) borrow [0] yields { ok(SceneTree) null(Fault) fault }
contract script.Probe.host.tree_of(Ctx, script.Probe) -> (SceneTree) ctx sync final { ok fault }
block script.Probe.host.tree_of check uses [node]
block script.Probe.host.tree_of call uses [node]

script.Probe.host.tree_of(Ctx, script.Probe) -> (SceneTree) {
start(c: Ctx, self: script.Probe):
    node: Node = pure view(self)
    alive: Empty+bool = load rt.object_alive(node)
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
    ask engine.call.Node.get_tree(node) @L3_12_22 {
        ok(t) -> done(t)
        null(e) -> failed(e)
    }
done(t1: SceneTree):
    end ok(t1)
gone():
    ask rt.fail.ObjectFreed(L3_12_22) @L3_12_22 {
        failed(e2) -> failed(e2)
    }
failed(f: Fault):
    end fault(f)
}
