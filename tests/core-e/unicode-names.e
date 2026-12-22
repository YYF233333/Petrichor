type 节点 = class
request release(节点) take [0] releases { reply() }
request 取(int) { 拿到(节点) }
contract 函数(int) -> (int) { ok }

函数(数量: int) -> (int) {
    scope 范围 {
        let (甲) = op[ask 取](数量) @函数#func_1 in
        values(数量)
    }
}
