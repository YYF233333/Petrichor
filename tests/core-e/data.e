request probe(int) { seen(Fault) failed(Fault) fault }
contract look(int) -> (Fault) { ok fault }

look(k: int) -> (Fault) {
    op[ask probe](k) @L1_1_2
}
