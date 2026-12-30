type Chain = { End(), More(Chain) }
request drop(Chain) take [0] releases { done() }
contract f() -> () { ok }
block f again uses [x]

f() -> () {
start():
    x: Chain = pure make.End()
    case x {
        End() -> again()
        More(t) -> tail(t)
    }
again():
    ask drop(x) @f#func_1 {
        done() -> out()
    }
tail(y: Chain):
    ask drop(y) @f#func_2 {
        done() -> out()
    }
out():
    end ok()
}
