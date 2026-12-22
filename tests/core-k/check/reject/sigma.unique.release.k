type Node = class
storage child(Node): Node
request release(Node) take [0] yields releases { reply() }
request drop(Node) take [0] releases { reply() }
request make(int) yields { made(Node) failed(Fault) }
request wait(Node) borrow [0] yields { reply(Ticket[int]) }
contract sum(int) -> (int) { ok }
contract adopt(Node, int) -> (int) ctx run final { ok fault stop }
block sum loop uses [n]
block sum body uses [n, i, acc]
block sum done uses [acc]
block adopt keep uses [o, k]
block adopt early uses [k]
block adopt fresh uses [o, k]
block adopt got uses [o]
block adopt drop uses [o]
block adopt waitIt uses [o]
block adopt sleep uses [o]
block adopt woke uses [o]
block adopt fin uses [o]
block adopt out uses [res]
block adopt halted uses [o]
block adopt stopped uses [r]
block adopt fail uses [o]
block adopt failed uses [e]

sum(int) -> (int) {
start(n: int):
    jump loop(0, 0)
loop(i: int, acc: int):
    more: bool = pure ltInt(i, n)
    case more {
        true() -> body()
        false() -> done()
    }
body():
    acc2: int = pure addInt(acc, i)
    i2: int = pure addInt(i, 1)
    jump loop(i2, acc2)
done():
    end ok(acc)
}

adopt(Node, int) -> (int) {
start(o: Node, k: int):
    cur: Empty+&Node = load child(o)
    case cur {
        Empty() -> fresh()
        Full(c) -> keep()
    }
keep():
    ask release(o) @adopt#func_1 {
        reply() -> early()
    }
early():
    end ok(k)
fresh():
    ask make(k) @adopt#func_2 {
        made(n0) -> got(n0)
        failed(e0) -> fail(e0)
    }
got(n: Node):
    old: Empty+Node = swap child(o, Full(n))
    case old {
        Empty() -> waitIt()
        Full(x0) -> drop(x0)
    }
drop(x: Node):
    ask release(x) @adopt#func_3 {
        reply() -> waitIt()
    }
waitIt():
    ask wait(o) @adopt#func_4 {
        reply(t0) -> sleep(t0)
    }
sleep(t: Ticket[int]):
    park t {
        resume(v) -> woke(v),
        stop(why) -> halted(why)
    }
woke(w: int):
    call sum(w) @adopt#func_5 {
        ok(total) -> fin(total)
    }
fin(res: int):
    ask release(o) @adopt#func_6 {
        reply() -> out()
    }
out():
    end ok(res)
halted(r: Reason):
    ask release(o) @adopt#func_7 {
        reply() -> stopped()
    }
stopped():
    end stop(r)
fail(e: Fault):
    ask release(o) @adopt#func_8 {
        reply() -> failed()
    }
failed():
    end fault(e)
}
