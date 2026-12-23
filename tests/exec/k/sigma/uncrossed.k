type Object = class
type GDExtensionManager = class extends Object
storage rt.object_alive(Object): bool ro shared
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request engine.call.GDExtensionManager.load_extension_from_function(GDExtensionManager, int, int) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(int) }
contract f(GDExtensionManager) -> () { ok }

f(GDExtensionManager) -> () {
start(n: GDExtensionManager):
    end ok()
}
