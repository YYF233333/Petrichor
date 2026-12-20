type SceneTree = class
request task.wait_signal(SceneTree) yields { waiting(Ticket[()]) failed(Fault) fault }
contract wait_frame(Ctx, SceneTree) -> (int) ctx run final { ok fault stop }

wait_frame(Ctx, SceneTree) -> (int) {
start(c: Ctx, tree: SceneTree):
    ask task.wait_signal[SceneTree, process_frame](tree) @L3_5_30 {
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
