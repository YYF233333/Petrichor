contract f(Reason) -> () { ok stop }

f(Reason) -> () {
start(r: Reason):
    end stop(r)
}
