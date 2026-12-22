type Node = class
type Timer = class extends Node
type Other = class
request use(Other) borrow [0] { done() }
contract see(Timer) -> () { ok }

see(t: Timer) -> () {
    op[ask use](op[view Other](t) @see#func_1) @see#func_2
}
