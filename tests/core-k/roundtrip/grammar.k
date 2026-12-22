type Obj = class
type Pair[X] = { Both(X, X), None() }
storage member(Obj): Empty+Obj
storage table(int, &V): (int, bool) ro shared
request release(Obj) take [0] yields releases { reply() }
request invoke(MethodBind, &V) borrow [1] yields { reply(CallError, V) failed(Fault) }
contract walk[X, Y: Obj](X, Y, Entry[walk]) -> (Y?) ctx run delta 1 thread main version v1 pre nonzero(#0) else Zero pre le(#0, 3) else High effects [reads, yields] { ok fault stop }
contract leaf() -> () { ok }
block walk loop facts [nonzero(n)] borrows [s caller]

walk[X, Y: Obj](X, Y, Entry[walk]) -> (Y?) {
start(x: X, y: Y, f: Entry[walk]):
    n: int = pure addInt(1, -2)
    b: bool = pure not(true)
    w: Empty+&Obj = load member(y)
    t: (int, bool) = load table[Obj](n, x)
    old: Empty+Obj = swap member(y, Empty)
    k: %Z. (Z, Entry[leaf]) = pure pack[Z](x)
    s: &Obj = pure borrow(y)
    g: { Hit(int), Miss() }?? = pure wrap(None, 0x3fe0000000000000, ℓ, walk#func_1, class#decl_0, hp#decl_0_name, Pose.tags#init_0, hp#getter_3, hp#setter_2_name, put#default1_7_2, hp#annotation0_1, 函数#func_4294967295)
    jump loop(n)
loop(i: int):
    r: Empty+Obj = swap member(y, Full(y))
    case b {
        true() -> loop(i)
        false() -> next()
    }
next():
    call f(x, y, f) @walk#func_2 {
        ok(z) -> back(z)
        fault(e) -> fail(e)
        stop(q) -> halt(q)
    }
back(z: Y?):
    ask invoke(m, s) @ℓ {
        reply(c, v) -> parked(v)
        failed(e) -> fail(e)
    }
parked(v: V):
    park v {
        resume(u) -> leave(u),
        stop(q) -> halt(q)
    }
leave(u: int):
    call leaf() @walk#func_3 { }
fail(e: Fault):
    end fault(e)
halt(q: Reason):
    end stop(q)
done():
    case n { }
}

leaf() -> () {
start():
    end ok()
}
