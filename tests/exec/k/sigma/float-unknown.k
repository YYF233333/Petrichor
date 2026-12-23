prim cubeFloat(float) -> float
contract f(float) -> (float) { ok }

f(float) -> (float) {
start(x: float):
    y: float = pure cubeFloat(x)
    end ok(y)
}
