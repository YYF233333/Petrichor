type SceneTree = class
type script.Waiter = class
type Task = class
request task.wait_signal.SceneTree.process_frame(SceneTree) borrow [0] yields { waiting(Ticket[()]) failed(Fault) fault }
request task.start.script.Waiter.wait_frame(Ctx, script.Waiter, SceneTree) borrow [1, 2] yields { started(Task) failed(Fault) fault }
request task.detach(Task, script.Waiter) borrow [0, 1] { done() failed(Fault) fault }
request task.release(Task) take [0] releases { done() }
contract script.Waiter.wait_frame(Ctx, script.Waiter, SceneTree) -> (int) ctx run final { ok fault stop }
contract script.Waiter.host.start(Ctx, script.Waiter, SceneTree) -> () ctx sync final { ok fault }
contract script.Waiter.host.start_dropped(Ctx, script.Waiter, SceneTree) -> () ctx sync final { ok fault }
block script.Waiter.host.start started uses [self]
block script.Waiter.host.start done uses [t1]
block script.Waiter.host.start undone uses [t1]

script.Waiter.wait_frame(Ctx, script.Waiter, SceneTree) -> (int) {
start(c: Ctx, self: script.Waiter, tree: SceneTree):
    ask task.wait_signal.SceneTree.process_frame(tree) @L3_5_30 {
        waiting(t) -> sleep(t)
        failed(e) -> failed(e)
    }
sleep(t1: Ticket[()]):
    park t1 {
        resume(v) -> woke(),
        stop(r) -> halted(r)
    }
woke():
    end ok(1)
halted(r1: Reason):
    end stop(r1)
failed(f: Fault):
    end fault(f)
}

script.Waiter.host.start(Ctx, script.Waiter, SceneTree) -> () {
start(c: Ctx, self: script.Waiter, tree: SceneTree):
    ask task.start.script.Waiter.wait_frame(c, self, tree) @L8_5_20 {
        started(t) -> started(t)
        failed(e) -> failed(e)
    }
started(t1: Task):
    ask task.detach(t1, self) @L8_5_29 {
        done() -> done()
        failed(e2) -> undone(e2)
    }
done():
    ask task.release(t1) @L8_5_20 {
        done() -> ok()
    }
ok():
    end ok()
undone(f2: Fault):
    ask task.release(t1) @L8_5_20 {
        done() -> failed(f2)
    }
failed(f: Fault):
    end fault(f)
}

script.Waiter.host.start_dropped(Ctx, script.Waiter, SceneTree) -> () {
start(c: Ctx, self: script.Waiter, tree: SceneTree):
    ask task.start.script.Waiter.wait_frame(c, self, tree) @L9_5_20 {
        started(t) -> started(t)
        failed(e) -> failed(e)
    }
started(t1: Task):
    ask task.release(t1) @L9_5_20 {
        done() -> ok()
    }
ok():
    end ok()
failed(f: Fault):
    end fault(f)
}
