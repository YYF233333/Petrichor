type Option[T] = { None(), Some(T) }
type Item = class
type Pose = (at: Item, size: int, name: Item)
type Order = { Idle(), Give(Item, int), Both(Item, Item) }
type Side = enum { LEFT = 0, RIGHT = 5, EAST = 5 }
type Box = { Full(Pose), Lost(Side) }
request release(Item) take [0] releases { reply() }
request drop_pose(Pose) take [0] releases { reply() }
request drop_order(Order) take [0] releases { reply() }
request drop_box(Box) take [0] releases { reply() }
request make(int) { made(Item) }
request use(Item) borrow [0] yields { used(int) }
request look(Pose) borrow [0] yields { seen(int) }
request drop_maybe(Item?) take [0] releases { reply() }
contract build(int) -> (Pose) { ok }
contract read(Pose) -> (int) { ok }
contract apart(Pose) -> (int) { ok }
contract carry(Order) -> (int) { ok }
contract peek(Order) -> (int) { ok }
contract flip(Side) -> (Side) { ok }
contract boxed(Side) -> (int) { ok }
contract maybe(bool) -> (int) { ok }

build(k: int) -> (Pose) {
    scope s {
        let (b) = op[ask make](1) @build#func_1 in
        let (a) = op[ask make](2) @build#func_2 in
        let (p) = op[make Pose](a, k, b) @build#func_3 in
        let (n) = op[ask look](p) @build#func_4 in
        p
    }
}

read(p: Pose) -> (int) {
    let (n) = op[ask use](op[field Pose name](p) @read#func_1) @read#func_2 in
    op[addInt](n, op[field Pose size](p) @read#func_3) @read#func_4
}

apart(p: Pose) -> (int) {
    case p {
        fields(at, size, name) -> return(op[addInt](op[ask use](at) @apart#func_1, size) @apart#func_2)
    }
}

carry(o: Order) -> (int) {
    case o {
        Idle() -> return(0)
        Give(item, n) -> return(op[addInt](op[ask use](item) @carry#func_1, n) @carry#func_2)
        Both(a, b) -> return(op[ask use](b) @carry#func_3)
    }
}

peek(o: Order) -> (int) {
    case op[borrow](o) @peek#func_1 {
        Idle() -> 0
        Give(item, n) -> op[addInt](op[ask use](item) @peek#func_2, op[ask use](item) @peek#func_3) @peek#func_4
        Both(a, b) -> op[ask use](b) @peek#func_5
    }
}

flip(s: Side) -> (Side) {
    case s {
        LEFT() -> op[make Side RIGHT]() @flip#func_1
        RIGHT() -> op[make Side LEFT]() @flip#func_2
    }
}

boxed(s: Side) -> (int) {
    scope s_0 {
        let (b) = op[make Box Lost](s) @boxed#func_1 in
        case op[borrow](b) @boxed#func_2 {
            Full(p) -> op[field Pose size](p) @boxed#func_3
            Lost(t) -> case t {
                LEFT() -> 1
                RIGHT() -> 2
            }
        }
    }
}

maybe(b: bool) -> (int) {
    scope s {
        let (m) = case b {
            false() -> op[make Item? None]() @maybe#func_1
            true() -> op[make Item? Some](op[ask make](3) @maybe#func_2) @maybe#func_3
        } in
        case op[borrow](m) @maybe#func_4 {
            None() -> 0
            Some(x) -> op[ask use](x) @maybe#func_5
        }
    }
}
