prim intOfFloat(float) -> int
contract f(float) -> (int) { ok }

f(float) -> (int) {
start(x: float):
    n: int = pure intOfFloat(x)
    end ok(n)
}
