launch(Task[int?], Binding, Task[int?]) -> (int?) {
start(p: Task[int?], b: Binding, z0: Task[int?]):
    out: Empty+Exit[int?] = load out(z0)
    case out {
        Full(z) -> consume(z)
        Empty() -> register()
    }
register():
    q: Nat = load nextTicket()
    next: Nat = pure successor(q)
    prev: Empty+Nat = swap nextTicket(Full(next))
    l: Link = pure link(z0, p, launch#func_1)
    a: Empty+Link = swap live(q, Full(l))
    b0: Empty+Nat = swap waits(p, Full(q))
    c: Empty+Nat = swap watchers(z0, Full(q))
    park q {
        resume(z) -> consume(z),
        stop(r) -> halt(r)
    }
consume(z: Exit[int?]):
    case z {
        ok(v) -> value(v)
        fault(e) -> pass(e, launch#func_1)
        stop(r) -> halt(r)
    }
pass(e: Fault, at: Site):
    path: Fault = pure hop(e, at)
    end fault(path)
halt(r: Reason):
    end stop(r)
value(v1: int?):
    case v1 {
        None() -> early()
        Some(x) -> present(x)
    }
early():
    end ok(None)
present(x: int):
    v2: Args[C.send] = pure A2(x, 8)
    state: State = load state[C]()
    case state {
        Cold() -> first()
        Ready() -> check()
        Failed(e) -> pass(e, launch#func_2)
    }
first():
    n: Nat = load nextSync()
    next: Nat = pure successor(n)
    prev: Empty+Nat = swap nextSync(Full(next))
    i: SyncId = pure sync(n)
    busy: State = pure Running(i, launch#func_2)
    old: Empty+State = swap state[C](Full(busy))
    call C._static_init(i) @launch#func_2 {
        ok() -> initialized()
        fault(e) -> failed(e)
    }
initialized():
    done: ExitVoid = pure ok()
    open: Empty+ExitVoid = swap planI(i, Full(done))
    ready: State = pure Ready()
    old: Empty+State = swap state[C](Full(ready))
    jump check()
failed(e: Fault):
    failedState: State = pure Failed(e)
    old: Empty+State = swap state[C](Full(failedState))
    jump pass(e, launch#func_2)
check():
    plan: Empty+Exit[int?] = load planP(p)
    case plan {
        Empty() -> create()
        Full(z) -> interrupted(z)
    }
interrupted(z: Exit[int?]):
    case z {
        stop(r) -> halt(r)
    }
create():
    n: Nat = load nextTask()
    next: Nat = pure successor(n)
    prev: Empty+Nat = swap nextTask(Full(next))
    f: Task[int] = pure task(n)
    who: Owner = pure run(p)
    oldOwner: Empty+Owner = swap owner(f, Full(who))
    oldSite: Empty+Site = swap launchSite(f, Full(launch#func_2))
    oldChild: Empty+Task[int] = swap child(p, Full(f))
    call step_C.send(f, v2) @launch#func_2 {
        ok(z) -> returned(z)
        fault(e) -> rejected(e)
    }
returned(z: Step[int]):
    case z {
        Returned(y) -> accepted(y)
    }
accepted(y: int):
    answer: Exit[int] = pure ok(y)
    open: Empty+Exit[int] = swap planF(f, Full(answer))
    jump publish(answer)
rejected(e: Fault):
    answer: Exit[int] = pure fault(e)
    jump publish(answer)
publish(z: Exit[int]):
    prev: Empty+Exit[int] = swap outF(f, Full(z))
    prior: Empty+Task[int] = swap child(p, Empty)
    case z {
        ok(y) -> handle(f)
        fault(e) -> owe(e)
    }
owe(e: Fault):
    prior: Empty+Fault = swap debt(p, f, Full(e))
    jump handle(f)
handle(v4: Task[int]):
    g: Owner = pure root(b)
    old: Empty+Owner = swap owner(v4, Full(g))
    moved: Empty+Fault = swap debt(p, v4, Empty)
    v6: int? = pure Some(6)
    end ok(v6)
}

C._static_init(SyncId) -> () {
start(i: SyncId):
    attached: bool = load debugger()
    case attached {
        true() -> pause()
        false() -> proceed()
    }
pause():
    ask debugBreak(C._static_init#func_1) @C._static_init#func_1 {
        reply() -> proceed()
    }
proceed():
    ask random[randi_range](0, 1) @C._static_init#func_2 {
        reply(x) -> draw(x)
    }
draw(v2: int):
    zero: bool = pure eqInt(v2, 0)
    case zero {
        true() -> divError()
        false() -> quotient()
    }
divError():
    i0: Nat = load nextFault()
    next: Nat = pure successor(i0)
    prev: Empty+Nat = swap nextFault(Full(next))
    stack: Stack = load activeStack()
    err: Fault = pure divZero(i0, C._static_init#func_3, v2, stack)
    exit: ExitVoid = pure fault(err)
    open: Empty+ExitVoid = swap planI(i, Full(exit))
    ask report(err) @C._static_init#func_3 {
        reply() -> reported()
    }
reported():
    end fault(err)
quotient():
    v3: int = pure quot64(1, v2)
    end ok()
}

step_C.send(Task[int], Args[C.send]) -> (Step[int]) {
start(f: Task[int], a: Args[C.send]):
    case a {
        A1(x) -> missing(x)
        A2(x, y) -> body(x, y)
    }
missing(z0: int):
    zero: bool = pure eqInt(z0, 0)
    case zero {
        true() -> divError()
        false() -> quotient()
    }
divError():
    i0: Nat = load nextFault()
    next: Nat = pure successor(i0)
    prev: Empty+Nat = swap nextFault(Full(next))
    stack: Stack = load activeStack()
    err: Fault = pure divZero(i0, step_C.send#func_1, z0, stack)
    exit: Exit[int] = pure fault(err)
    open: Empty+Exit[int] = swap planF(f, Full(exit))
    ask report(err) @step_C.send#func_1 {
        reply() -> reported()
    }
reported():
    end fault(err)
quotient():
    v1: int = pure quot64(10, z0)
    jump body(z0, v1)
body(z0: int, z1: int):
    z: Step[int] = pure Returned(z1)
    end ok(z)
}
