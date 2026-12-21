contract f(Ticket[int]) -> (int) ctx sync final { ok }

f(Ticket[int]) -> (int) {
start(t: Ticket[int]):
    park t {
        resume(v) -> got(v),
        stop(w) -> halted(w)
    }
got(n: int):
    end ok(n)
halted(r: Reason):
    end ok(0)
}
