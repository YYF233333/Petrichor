type Object = class
type Item = class extends Object
type Side = enum { LEFT = 0, RIGHT = 5 }
prim posmodInt(int, int) -> int pre divisorOk(#1) else IntDivByZero
prim text.eq(String, String) -> bool
prim text.length(String) -> int
prim object.same(Object, Object) -> bool
prim enum.int[Side](Side) -> int
prim util.clampi(int, int, int) -> int
storage title(Item): String empty SlotEmpty
request rt.fail.IntDivByZero(Site) fails IntDivByZero { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request value.copy[String](String) borrow [0] { done(String) }
request value.drop[String](String) take [0] releases { done() }
contract wrap(int, int) -> (int) { ok fault }
contract named(&Item, String) -> (int) { ok fault }
contract side(Side) -> (int) { ok fault }
contract clamped(int) -> (int) { ok fault }

wrap(a: int, b: int) -> (int) {
    op[posmodInt](a, b) @wrap#func_1
}

named(self: &Item, name: String) -> (int) {
    case op[text.eq](op[load title](self) @named#func_1, name) @named#func_2 {
        true() -> op[text.length](name) @named#func_3
        false() -> op[text.length](op[load title](self) @named#func_4) @named#func_5
    }
}

side(s: Side) -> (int) {
    op[enum.int[Side]](s) @side#func_1
}

clamped(n: int) -> (int) {
    op[subInt](op[util.clampi](n, 0, 10) @clamped#func_1, op[util.clampi](n, 0, 10) @clamped#func_2) @clamped#func_3
}
