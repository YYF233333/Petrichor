type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request find(int) { found(Empty+Node) }
request flag(int) { got(bool) }
request count(int) { got(int) }
request wait(int) { reply(Ticket[int]) }
contract drop(int) -> (int) { ok fault }
contract look(int) -> (int) { ok fault }
contract clear(int) -> (int) { ok fault }
contract add(int) -> (int) { ok fault }
contract pick(int) -> (int) { ok fault }
contract body(int) -> (Node) ctx run final { ok fault stop }
contract tick(int) -> (int) ctx run final { ok fault stop }

drop(k: int) -> (int) {
    scope s {
        let (a) = op[ask make](k) @drop#func_1 in
        values(k)
    }
}

look(k: int) -> (int) {
    let (t) = op[ask find](k) @look#func_1 in
    case t {
        Empty() -> return(0)
        Full(n) -> return(1)
    }
}

clear(k: int) -> (int) {
    scope s {
        let (t) = op[ask find](k) @clear#func_1 in
        values(k)
    }
}

add(k: int) -> (int) {
    op[addInt](op[ask count](k) @add#func_1, 1) @add#func_2
}

pick(k: int) -> (int) {
    case op[ask flag](k) @pick#func_1 {
        false() -> values(0)
        true() -> values(1)
    }
}

body(k: int) -> (Node) {
    let (a) = op[ask make](k) @body#func_1 in
    let (b) = op[ask make](k) @body#func_2 in
    return(a)
}

tick(k: int) -> (int) {
    await(op[ask wait](k) @tick#func_1) @tick#func_2
}
