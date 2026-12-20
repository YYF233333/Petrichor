type Object = class
request task.wait_signal(Object) yields { waiting(Ticket[()]) failed(Fault) fault }
contract wait_ping(Ctx, Object) -> (int) ctx run final { ok fault stop }

wait_ping(Ctx, Object) -> (int) {
start(c: Ctx, source: Object):
    ask task.wait_signal[Object, ping](source) @L3_5_20 {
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
