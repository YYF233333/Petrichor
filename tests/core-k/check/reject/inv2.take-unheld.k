type Node = class
storage child(Node): Node own
request release(Node) take [0] yields { reply() }
request make(int) yields { made(Node) give [0] failed(Fault) }
request wait(Node) yields { reply(Ticket[int]) }
contract sum(int) -> (int) { ok }
contract adopt(Node, int) -> (int) ctx run take [0] { ok fault stop }
block adopt start holds [o]
block adopt keep holds [o]
block adopt loose holds [o]
block adopt fresh holds [o]
block adopt got holds [o, n]
block adopt drop holds [o, x]
block adopt waitIt holds [o]
block adopt sleep holds [o]
block adopt woke holds [o]
block adopt fin holds [o]
block adopt halted holds [o]
block adopt fail holds [o]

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
    cur: Empty+Node = load child(o)
    case cur {
        Empty() -> fresh()
        Full(c) -> loose(c)
    }
keep():
    ask release(o) @L1_1_2 {
        reply() -> early()
    }
loose(cc: Node):
    ask release(cc) @L9_1_2 {
        reply() -> keep()
    }
early():
    end ok(k)
fresh():
    ask make(k) @L2_1_2 {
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
    ask release(x) @L3_1_2 {
        reply() -> waitIt()
    }
waitIt():
    ask wait(o) @L4_1_2 {
        reply(t0) -> sleep(t0)
    }
sleep(t: Ticket[int]):
    park t {
        resume(v) -> woke(v),
        stop(why) -> halted(why)
    }
woke(w: int):
    call sum(w) @L5_1_2 {
        ok(total) -> fin(total)
    }
fin(res: int):
    ask release(o) @L6_1_2 {
        reply() -> out()
    }
out():
    end ok(res)
halted(r: Reason):
    ask release(o) @L7_1_2 {
        reply() -> stopped()
    }
stopped():
    end stop(r)
fail(e: Fault):
    ask release(o) @L8_1_2 {
        reply() -> failed()
    }
failed():
    end fault(e)
}
