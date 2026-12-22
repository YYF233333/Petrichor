type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) }
request failDiv(Site) fails IntDivByZero { failed(Fault) fault }
contract quot(int, int) -> (int) { ok fault }
contract quot7(int) -> (int) { ok fault }
contract quot0(int) -> (int) { ok fault }

quot(a: int, b: int) -> (int) {
    let (n) = op[ask make](1) @quot#func_1 in
    return(op[divInt](a, b) @quot#func_2)
}

quot7(a: int) -> (int) {
    return(op[divInt](a, 7) @quot7#func_1)
}

quot0(a: int) -> (int) {
    return(op[divInt](a, 0) @quot0#func_1)
}
