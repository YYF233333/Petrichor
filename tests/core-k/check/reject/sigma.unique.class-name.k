type A = class
type int = class extends A
contract up(int) -> (A) { ok }

up(int) -> (A) {
start0(x_0: int):
    y_1: A = pure view(x_0)
    end ok(y_1)
}
