type Node = class
type Timer = class extends Node
type Other = class
request use(Other) borrow [0] { done() }
contract see(Timer) -> () { ok }

see(t: Timer) -> () {
    op[ask use](op[view Other](t) @L1_1_2) @L1_1_3
}
