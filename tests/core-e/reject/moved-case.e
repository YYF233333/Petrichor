type Node = class
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request use(Node) borrow [0] { used(int) }
request find(int) { found(Empty+Node) }
contract f(int) -> (int) { ok fault }

f(k: int) -> (int) {
    let (b) = op[ask find](1) @f#func_1 in
    case b {
        Empty() -> return(k)
        Full(o) -> let (o2) = replace(o, op[ask make](2) @f#func_2) in
        case b {
            Empty() -> return(k)
            Full(p) -> seq(
                op[ask use](p) @f#func_3,
                return(k)
            )
        }
    }
}
