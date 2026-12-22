contract f(int) -> (int) { ok }

f(int) -> (int) {
start(n: int):
    end ok(n)
lost(r: int):
    jump lost(r)
}
