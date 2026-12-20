request poke(int) { done() }
request poke(bool) { done() }
contract f(int) -> (int) { ok }
block f out uses [n_0]

f(int) -> (int) {
start0(n_0: int):
    ask poke(n_0) @L1_1_2 {
        done() -> out()
    }
out():
    end ok(n_0)
}
