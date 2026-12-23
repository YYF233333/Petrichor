request drop[Array](Array) take [0] releases { done() }
contract f(Array[int]) -> (Array) { ok }

f(xs: Array[int]) -> (Array) {
    op[view Array](xs) @f#func_1
}
