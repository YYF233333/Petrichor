type Option[T] = { None(), Some(T) }
type Item = class
type Point = (x: int, y: int)
type Owned = (held: Item, plain: int)
type Nest = (first: Owned, flag: bool, last: Owned)
type Pair[A, B] = (a: A, b: B)
storage home(Point): Item
request release(Item) take [0] releases { reply() }
request drop_owned(Owned) take [0] releases { reply() }
request drop_nest(Nest) take [0] releases { reply() }
request drop_maybe(Item?) take [0] releases { reply() }
request drop_deep(Item??) take [0] releases { reply() }
request drop_pair(Pair[Item?, int]) take [0] releases { reply() }
request make(int) { made(Item) }
request use(Item) borrow [0] yields { used(int) }
request look(Owned) borrow [0] yields { seen(int) }
request locate(int) { at(Point) failed(Fault) fault }
request find(int) yields { found(Pair[Item?, int]) }
contract swing(int) -> (Point) { ok }
contract turn(int, Point, int) -> (Point, int) { ok }
contract somes(int) -> (int) { ok }
contract hold(int) -> (int) { ok }
contract nest(int, Item) -> (Nest) { ok }
contract inner(Nest) -> (int) { ok }
contract open(Nest) -> (Item) { ok }
contract reach(int) -> (int) { ok }
contract deep(int) -> (Item??) { ok }
contract depth(Item??) -> (int) { ok }
contract counts(int??) -> (int) { ok }
contract generic(Pair[Item?, int]) -> (Pair[int, Item?]) { ok }
contract move(int, Item) -> (int) { ok }
contract asked(int) -> (int) { ok fault }
contract found(int) -> (Item?) { ok }

swing(n: int) -> (Point) {
    join {
        loop(i: int, p: Point) = case op[ltInt](i, n) @swing#func_1 {
            false() -> return(p)
            true() -> jump loop(op[addInt](i, 1) @swing#func_2, op[make Point](op[field Point y](p) @swing#func_3, op[addInt](op[field Point x](p) @swing#func_4, i) @swing#func_5) @swing#func_6)
        }
    } in
    jump loop(0, op[make Point](3, 4) @swing#func_7)
}

turn(n: int, q: Point, b: int) -> (Point, int) {
    join {
        loop(i: int, p: Point, a: int) = case op[ltInt](i, n) @turn#func_1 {
            false() -> return(p, a)
            true() -> jump loop(op[addInt](i, 1) @turn#func_2, op[make Point](op[field Point y](p) @turn#func_3, a) @turn#func_4, op[field Point x](p) @turn#func_5)
        }
    } in
    jump loop(0, q, b)
}

somes(n: int) -> (int) {
    join {
        loop(i: int, acc: int, last: int?) = case op[ltInt](i, n) @somes#func_1 {
            false() -> case last {
                None() -> return(acc)
                Some(v) -> return(op[addInt](acc, v) @somes#func_2)
            }
            true() -> let (sum) = case last {
                None() -> acc
                Some(v) -> op[addInt](acc, v) @somes#func_3
            } in
            let (next) = case last {
                None() -> op[make int? Some](i) @somes#func_4
                Some(v) -> op[make int? None]() @somes#func_5
            } in
            jump loop(op[addInt](i, 1) @somes#func_6, sum, next)
        }
    } in
    jump loop(0, 0, op[make int? None]() @somes#func_7)
}

hold(n: int) -> (int) {
    join {
        loop(i: int, acc: int) = case op[ltInt](i, n) @hold#func_1 {
            false() -> return(acc)
            true() -> jump loop(op[addInt](i, 1) @hold#func_2, scope s {
                let (v) = op[make Owned](op[ask make](i) @hold#func_3, i) @hold#func_4 in
                op[addInt](op[ask look](v) @hold#func_5, op[ask use](op[field Owned held](v) @hold#func_6) @hold#func_7) @hold#func_8
            })
        }
    } in
    jump loop(0, 0)
}

nest(n: int, a: Item) -> (Nest) {
    let (b) = op[ask make](n) @nest#func_1 in
    op[make Nest](op[make Owned](a, n) @nest#func_2, true, op[make Owned](b, 7) @nest#func_3) @nest#func_4
}

inner(v: Nest) -> (int) {
    let (last) = op[field Nest last](v) @inner#func_1 in
    let (n) = op[ask look](last) @inner#func_2 in
    let (m) = op[ask use](op[field Owned held](op[field Nest first](v) @inner#func_3) @inner#func_4) @inner#func_5 in
    op[addInt](op[field Owned plain](last) @inner#func_6, op[addInt](n, m) @inner#func_7) @inner#func_8
}

open(v: Nest) -> (Item) {
    case v {
        fields(first, flag, last) -> case first {
            fields(held, plain) -> case flag {
                false() -> return(held)
                true() -> case last {
                    fields(other, m) -> return(other)
                }
            }
        }
    }
}

reach(n: int) -> (int) {
    let (a) = op[ask make](0) @reach#func_1 in
    let (v) = op[direct nest](n, a) @reach#func_2 in
    op[direct inner](v) @reach#func_3
}

deep(n: int) -> (Item??) {
    case op[eqInt](n, 0) @deep#func_1 {
        true() -> op[make Item?? None]() @deep#func_2
        false() -> case op[eqInt](n, 1) @deep#func_3 {
            true() -> op[make Item?? Some](op[make Item? None]() @deep#func_4) @deep#func_5
            false() -> op[make Item?? Some](op[make Item? Some](op[ask make](n) @deep#func_6) @deep#func_7) @deep#func_8
        }
    }
}

depth(v: Item??) -> (int) {
    case op[borrow](v) @depth#func_1 {
        None() -> 0
        Some(w) -> case w {
            None() -> 1
            Some(x) -> op[ask use](x) @depth#func_2
        }
    }
}

counts(v: int??) -> (int) {
    case v {
        None() -> return(-2)
        Some(w) -> case w {
            None() -> return(-1)
            Some(x) -> return(x)
        }
    }
}

generic(v: Pair[Item?, int]) -> (Pair[int, Item?]) {
    case v {
        fields(a, b) -> return(op[make Pair[int, Item?]](b, a) @generic#func_1)
    }
}

move(k: int, v: Item) -> (int) {
    let (p) = op[make Point](k, 1) @move#func_1 in
    let (old) = op[swapIn home](p, v) @move#func_2 in
    case op[borrow](old) @move#func_3 {
        Empty() -> op[field Point x](p) @move#func_4
        Full(was) -> op[ask use](was) @move#func_5
    }
}

asked(n: int) -> (int) {
    let (p) = op[ask locate](n) @asked#func_1 in
    op[field Point y](p) @asked#func_2
}

found(n: int) -> (Item?) {
    case op[ask find](n) @found#func_1 {
        fields(a, b) -> return(a)
    }
}
