type Resource = class
type script.Pinged = class
type Task = class
request task.wait_signal.Resource.changed(Resource) borrow [0] yields { waiting(Ticket[()]) failed(Fault) fault }
request task.start.script.Pinged.wait_ping(Ctx, script.Pinged, Resource) borrow [1, 2] yields { started(Task) failed(Fault) fault }
request task.detach(Task, script.Pinged) borrow [0, 1] { done() failed(Fault) fault }
request task.release(Task) take [0] releases { done() }
contract script.Pinged.wait_ping(Ctx, script.Pinged, Resource) -> (int) ctx run final { ok fault stop }
contract script.Pinged.host.start(Ctx, script.Pinged, Resource) -> () ctx sync final { ok fault }
block script.Pinged.host.start started uses [self]
block script.Pinged.host.start done uses [t1]
block script.Pinged.host.start undone uses [t1]

script.Pinged.wait_ping(Ctx, script.Pinged, Resource) -> (int) {
start(c: Ctx, self: script.Pinged, source: Resource):
    ask task.wait_signal.Resource.changed(source) @L3_5_30 {
        waiting(t) -> sleep(t)
        failed(e) -> failed(e)
    }
sleep(t1: Ticket[()]):
    park t1 {
        resume(v) -> woke(),
        stop(r) -> halted(r)
    }
woke():
    end ok(2)
halted(r1: Reason):
    end stop(r1)
failed(f: Fault):
    end fault(f)
}

script.Pinged.host.start(Ctx, script.Pinged, Resource) -> () {
start(c: Ctx, self: script.Pinged, source: Resource):
    ask task.start.script.Pinged.wait_ping(c, self, source) @L8_5_20 {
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
