H12(MethodBind, O, Seg[&V], Trace, SyncId) -> (V) {
send(m: MethodBind, o: O, args: Seg[&V], stack: Trace, u: SyncId):
    ask invoke[MethodBind](m, o, args) @ℓ {
        reply(s, v) -> returned(s, v)
    }
returned(s: CallError, v: V):
    good: bool = pure isOK(s)
    case good {
        true() -> done(v)
        false() -> failed(s, v)
    }
failed(s: CallError, v: V):
    i: Nat = load nextFault()
    j: Nat = pure successor(i)
    old: Empty+Nat = swap nextFault(Full(j))
    err: Fault = pure describeCall(i, ℓ, s, stack)
    z: Exit[V] = pure fault(err)
    open: Empty+Exit[V] = swap plan(u, Full(z))
    ask report(err) @ℓ {
        reply() -> dropResult(err, v)
    }
dropResult(err: Fault, v: V):
    ask release(v) @ℓ {
        reply() -> out(err)
    }
out(e: Fault):
    end fault(e)
done(v: V):
    end ok(v)
}
