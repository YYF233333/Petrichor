contract f(func(int) -> int) -> (func({ A1(int) }) -> int) { ok }

f(func(int) -> int) -> (func({ A1(int) }) -> int) {
start(g: func(int) -> int):
    h: func({ A1(int) }) -> int = pure view(g)
    end ok(h)
}
