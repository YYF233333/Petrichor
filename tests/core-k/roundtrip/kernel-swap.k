install(TaskId, ObjectId, Binding, &V) -> () {
start(t: TaskId, o: ObjectId, b: Binding, src: &V):
    ask obtain(src) @ℓ {
        reply(v) -> got(t, o, b, v)
    }
got(t: TaskId, o: ObjectId, b: Binding, v: V):
    p: Empty+Z = load plan(t)
    case p {
        Empty() -> now(t, o, b, v)
        Full(z) -> abandon(t, v, z)
    }
now(t: TaskId, o: ObjectId, b: Binding, v: V):
    curr: Empty+Binding = load binding(o)
    case curr {
        Empty() -> lostTarget(t, b, v, curr)
        Full(c) -> compare(t, b, v, curr, c)
    }
compare(t: TaskId, b: Binding, v: V, curr: Empty+Binding, c: Binding):
    yes: bool = pure same(c, b)
    case yes {
        true() -> put(t, b, v)
        false() -> lostTarget(t, b, v, curr)
    }
put(t: TaskId, b: Binding, v: V):
    prev: Empty+V = swap slot(b, Full(v))
    case prev {
        Empty() -> done()
        Full(old) -> retire(t, old)
    }
retire(t: TaskId, old: V):
    ask release(old) @ℓ {
        reply() -> after(t)
    }
after(t: TaskId):
    p: Empty+Z = load plan(t)
    case p {
        Empty() -> done()
        Full(z) -> stopped(z)
    }
abandon(t: TaskId, v: V, z: Z):
    prev: Empty+V = swap pending(t, Full(v))
    jump stopped(z)
stopped(z: Z):
    case z {
        stop(r) -> halt(r)
    }
halt(r: Reason):
    end stop(r)
lostTarget(t: TaskId, b: Binding, v: V, curr: Empty+Binding):
    i: Nat = load nextFault()
    j: Nat = pure successor(i)
    prev: Empty+Nat = swap nextFault(Full(j))
    stack: Stack = load activeStack()
    e: Fault = pure lost(i, ℓ, b, curr, stack)
    z: Z = pure fault(e)
    prior: Empty+Z = swap plan(t, Full(z))
    rest: Empty+V = swap pending(t, Full(v))
    ask report(e) @ℓ {
        reply() -> fail(e)
    }
fail(e: Fault):
    end fault(e)
done():
    end ok()
}
