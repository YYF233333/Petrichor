request drop[Array](Array) take [0] releases { done() }
contract f(Array[int]) -> (Array) { ok }

f(Array[int]) -> (Array) {
start(xs: Array[int]):
    ys: Array = pure view(xs)
    end ok(ys)
}
