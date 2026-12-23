prim addInt(int, int) -> int
contract f(int) -> (int) { ok }

f(int) -> (int) {
start(a: int):
    b: int = pure addInt(a, a)
    end ok(b)
}
