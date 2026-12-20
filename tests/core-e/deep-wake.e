type Node = class
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request release(Node) take [0] releases { reply() }
request make(int) { made(Node) failed(Fault) fault }
request wait(Node) borrow [0] { reply(Ticket[int]) }
request note(int) { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract step(int) -> (int) delta 1 { ok fault }
contract body(Node, int) -> (Node) ctx run final { ok fault stop }

step(n: int) -> (int) {
    n
}

body(o: Node, k: int) -> (Node) {
    let (a) = op[ask make](k) @L2_1_2 in
    let (t) = op[ask wait](a) @L3_1_2 in
    let (v) = await(t) @L4_1_2 in
    seq(
        op[ask note](v) @L5_1_2,
        let (w) = op[direct step](v) @L6_1_2 in
        return(a)
    )
}
