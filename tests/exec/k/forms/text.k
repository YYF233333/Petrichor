request release_text(String) take [0] releases { reply() }
request say(String) borrow [0] { done(int) }
contract f(int) -> (int) { ok }
block f done1 uses [x_0]

f(int) -> (int) {
start0(x_0: int):
    ask say("a") @f#func_1 {
        done(y_1) -> done1(y_1)
    }
done1(z_2: int):
    end ok(z_2)
}
