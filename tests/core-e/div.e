type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) give [0] }
request failDiv(Site) fails IntDivByZero { failed(Fault) fault }
contract quot(int, int) -> (int) { ok fault }
contract quot7(int) -> (int) { ok fault }
contract quot0(int) -> (int) { ok fault }

quot(a: int, b: int) -> (int) {
    let (n) = op[ask make](1) @L1_1_9 in
    return(op[divInt](a, b) @L2_8_13)
}

quot7(a: int) -> (int) {
    return(op[divInt](a, 7) @L5_12_17)
}

quot0(a: int) -> (int) {
    return(op[divInt](a, 0) @L8_12_17)
}
