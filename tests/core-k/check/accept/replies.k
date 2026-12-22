request pick(int) { r1() r2() r3() r4() r5() r6() r7() r8() r9() }
contract spin(int) -> (int) { ok }
block spin done uses [n]

spin(int) -> (int) {
start(n: int):
    ask pick(n) @spin#func_1 {
        r1() -> start(n)
        r2() -> start(n)
        r3() -> start(n)
        r4() -> start(n)
        r5() -> start(n)
        r6() -> start(n)
        r7() -> start(n)
        r8() -> start(n)
        r9() -> done()
    }
done():
    end ok(n)
}
