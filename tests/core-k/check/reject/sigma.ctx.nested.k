type Task[R] = class
contract main(Empty+Ctx, Reason) -> () ctx sync final { ok }
contract f(Empty+Ctx, Reason) -> () { ok stop }
block f branch uses [reason]
block f halt uses [reason, ctx] facts [isRun(ctx)]

main(Empty+Ctx, Reason) -> () {
start(opt: Empty+Ctx, reason: Reason):
    call f(opt, reason) @main#func_1 {
        ok() -> done()
    }
done():
    end ok()
}

f(Empty+Ctx, Reason) -> () {
start(opt: Empty+Ctx, reason: Reason):
    case opt {
        Empty() -> done()
        Full(payload) -> branch(payload)
    }
branch(ctx: Ctx):
    case ctx {
        sync(i) -> done()
        run(t) -> halt()
    }
halt():
    end stop(reason)
done():
    end ok()
}
