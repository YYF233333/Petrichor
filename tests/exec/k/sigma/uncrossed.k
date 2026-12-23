type Object = class
type Node = class extends Object
storage rt.object_alive(Object): bool ro shared
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request engine.call.Node.set_name(Node, int) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok() }
contract f(Node) -> () { ok }

f(Node) -> () {
start(n: Node):
    end ok()
}
