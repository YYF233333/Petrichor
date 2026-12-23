type Side = enum { LEFT = 0, RIGHT = 5 }
contract f(bool) -> (Side) { ok }

f(b: bool) -> (Side) {
    case b {
        true() -> op[make Side LEFT]() @f#func_1
        false() -> op[make Side RIGHT]() @f#func_2
    }
}
