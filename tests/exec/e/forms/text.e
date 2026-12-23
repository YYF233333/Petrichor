request release_text(String) take [0] releases { reply() }
request say(String) borrow [0] { done(int) }
contract f(int) -> (int) { ok }

f(x: int) -> (int) {
    op[ask say]("a") @f#func_1
}
