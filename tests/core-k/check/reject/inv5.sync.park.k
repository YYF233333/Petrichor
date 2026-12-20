contract f(Ticket[int]) -> (int) { ok stop }

f(Ticket[int]) -> (int) {
start(t: Ticket[int]):
    park t {
        resume(v) -> got(v),
        stop(w) -> halted(w)
    }
got(n: int):
    end ok(n)
halted(r: Reason):
    end stop(r)
}
