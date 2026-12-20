relay(TaskId, Object, Task[U]) -> (R) {
start(t: TaskId, x: Object, u: Task[U]):
    ready: Empty+Z = load out(u)
    case ready {
        Full(z) -> consume(z)
        Empty() -> register(t, u)
    }
register(t: TaskId, u: Task[U]):
    q: Nat = load nextTicket()
    next: Nat = pure successor(q)
    prev: Empty+Nat = swap nextTicket(Full(next))
    l: Link = pure link(u, t, ℓ)
    a: Empty+Link = swap live(q, Full(l))
    b: Empty+Nat = swap waits(t, Full(q))
    c: Empty+Nat = swap watchers(u, Full(q))
    park q {
        resume(z) -> consume(z),
        stop(r) -> halt(r)
    }
consume(z: Z):
    case z {
        ok(y) -> split(y)
        fault(e) -> pass(e)
        stop(r) -> halt(r)
    }
split(y: U):
    case y {
        Ok(n) -> success(n)
        Err(i) -> early(i)
    }
success(n: int):
    v: R = pure Ok(n)
    end ok(v)
early(i: int):
    f: float = pure widen64(i)
    v: R = pure Err(f)
    end ok(v)
pass(e: Fault):
    w: Fault = pure hop(e, ℓ)
    end fault(w)
halt(r: Reason):
    end stop(r)
}
