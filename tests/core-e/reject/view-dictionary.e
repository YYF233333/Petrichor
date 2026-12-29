request drop[Dictionary](Dictionary) take [0] releases { done() }
contract table(Dictionary[Variant, Variant]) -> (Dictionary) { ok }

table(xs: Dictionary[Variant, Variant]) -> (Dictionary) {
    op[view Dictionary](xs) @table#func_1
}
