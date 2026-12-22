type 节点 = class
request release(节点) take [0] releases { reply() }
request 取(int) { 拿到(节点) }
contract 函数(int) -> (int) { ok }
block 函数 拿到1 uses [数量_0]
block 函数 rel2 uses [数量_0]

函数(int) -> (int) {
start0(数量_0: int):
    ask 取(数量_0) @函数#func_1 {
        拿到(y_1) -> 拿到1(y_1)
    }
拿到1(z_2: 节点):
    ask release(z_2) @ℓ {
        reply() -> rel2()
    }
rel2():
    end ok(数量_0)
}
