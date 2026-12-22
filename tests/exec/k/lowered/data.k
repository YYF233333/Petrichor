request probe(int) { seen(Fault) failed(Fault) fault }
contract look(int) -> (Fault) { ok fault }
block look seen1 uses [k_0]

look(int) -> (Fault) {
start0(k_0: int):
    ask probe(k_0) @look#func_1 {
        seen(y_1) -> seen1(y_1)
        failed(y_3) -> failed2(y_3)
    }
seen1(z_2: Fault):
    end ok(z_2)
failed2(z_4: Fault):
    end fault(z_4)
}
