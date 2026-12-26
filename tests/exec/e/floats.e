type Option[T] = { None(), Some(T) }
type Speed = (x: float, y: float)
type Hit = { Miss(), At(Speed, float?), Id(int) }
request weigh(float, Hit) { weighed(float) }
contract pick(bool) -> (float) { ok }
contract pack(float) -> (Hit) { ok }
contract turn(int, Speed) -> (Speed) { ok }
contract most(Hit) -> (float) { ok }
contract asked(float) -> ((float, bool)) { ok }

pick(b: bool) -> (float) {
    case b {
        true() -> 0x3ff8000000000000
        false() -> 0x8000000000000000
    }
}

pack(x: float) -> (Hit) {
    op[make Hit At](op[make Speed](x, 0x7ff0000000000000) @pack#func_1, op[make float? Some](x) @pack#func_2) @pack#func_3
}

turn(n: int, v: Speed) -> (Speed) {
    join {
        loop(i: int, at: Speed) = case op[ltInt](i, n) @turn#func_1 {
            false() -> return(at)
            true() -> jump loop(op[addInt](i, 1) @turn#func_2, op[make Speed](op[field Speed y](at) @turn#func_3, op[field Speed x](at) @turn#func_4) @turn#func_5)
        }
    } in
    jump loop(0, v)
}

most(h: Hit) -> (float) {
    case h {
        Miss() -> 0x7ff8000000000000
        At(v, more) -> case more {
            None() -> op[field Speed x](v) @most#func_1
            Some(x) -> x
        }
        Id(n) -> 0x0000000000000001
    }
}

asked(x: float) -> ((float, bool)) {
    let (y) = op[ask weigh](x, op[make Hit At](op[make Speed](x, x) @asked#func_1, op[make float? None]() @asked#func_2) @asked#func_3) @asked#func_4 in
    op[make (float, bool)](y, true) @asked#func_5
}
