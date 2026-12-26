type Option[T] = { None(), Some(T) }
type Item = class
type Result[R, E] = { Ok(R), Err(E) }
type Way = enum { UP = 1, DOWN = 2, LEFT = 3, RIGHT = 4, NORTH = 1 }
type Flag = enum { A = 1, B = 16, C = 256, D = 65536 }
type Sign = enum { MINUS = -1, PLUS = 1 }
type Back = enum { ON = 1, OFF = 0 }
type Only = enum { ONE = 7 }
type Wide = enum { LOW = -9223372036854775808, MID = 0, HIGH = 9223372036854775807 }
type Point = (x: int, y: int)
type Order = { Idle(), Move(to: Point, way: Way), Give(what: Item), Swap(Item, Item?, bool) }
type Plan = (first: Order, tries: int, then: Order?)
type Cell = { Just(Plan) }
storage seen(Order): int
storage noted(int?): int
request release(Item) take [0] releases { reply() }
request drop_maybe(Item?) take [0] releases { reply() }
request drop_order(Order) take [0] releases { reply() }
request drop_later(Order?) take [0] releases { reply() }
request drop_plan(Plan) take [0] releases { reply() }
request drop_cell(Cell) take [0] releases { reply() }
request drop_result(Result[Order, int]) take [0] releases { reply() }
request use(Item) borrow [0] yields { used(int) }
request look(Order) borrow [0] yields { seen(int) }
request next(int) yields { order(Result[Order, int]) }
contract turn(Way) -> (Way) { ok }
contract bits(Flag) -> (int) { ok }
contract sign(Sign) -> (Back) { ok }
contract back(Back) -> (Sign) { ok }
contract only(Only) -> (int) { ok }
contract wide(Wide) -> (Wide) { ok }
contract step(Order) -> (int) { ok }
contract peek(Order) -> (int) { ok }
contract plan(Order, Item) -> (Cell) { ok }
contract run(Cell) -> (int) { ok }
contract follow(int) -> (int) { ok }
contract spin(int, Order) -> (Order, Way) { ok }
contract mark(int, int?) -> (int) { ok }
contract tell(Result[Order, int]) -> (Order?) { ok }

turn(w: Way) -> (Way) {
    case w {
        UP() -> op[make Way RIGHT]() @turn#func_1
        DOWN() -> op[make Way LEFT]() @turn#func_2
        LEFT() -> op[make Way UP]() @turn#func_3
        RIGHT() -> op[make Way DOWN]() @turn#func_4
    }
}

bits(f: Flag) -> (int) {
    case f {
        A() -> 1
        B() -> 2
        C() -> 3
        D() -> 4
    }
}

sign(s: Sign) -> (Back) {
    case s {
        MINUS() -> op[make Back OFF]() @sign#func_1
        PLUS() -> op[make Back ON]() @sign#func_2
    }
}

back(b: Back) -> (Sign) {
    case b {
        ON() -> op[make Sign PLUS]() @back#func_1
        OFF() -> op[make Sign MINUS]() @back#func_2
    }
}

only(o: Only) -> (int) {
    case o {
        ONE() -> 1
    }
}

wide(w: Wide) -> (Wide) {
    case w {
        LOW() -> op[make Wide MID]() @wide#func_1
        MID() -> op[make Wide HIGH]() @wide#func_2
        HIGH() -> op[make Wide LOW]() @wide#func_3
    }
}

step(o: Order) -> (int) {
    case o {
        Idle() -> return(0)
        Move(to, way) -> return(op[addInt](op[field Point x](to) @step#func_1, case way {
            UP() -> 10
            DOWN() -> 20
            LEFT() -> 30
            RIGHT() -> 40
        }) @step#func_2)
        Give(what) -> return(op[ask use](what) @step#func_3)
        Swap(a, b, now) -> case b {
            None() -> return(op[ask use](a) @step#func_4)
            Some(c) -> case now {
                true() -> return(op[ask use](c) @step#func_5)
                false() -> return(-1)
            }
        }
    }
}

peek(o: Order) -> (int) {
    case op[borrow](o) @peek#func_1 {
        Idle() -> 0
        Move(to, way) -> op[field Point y](to) @peek#func_2
        Give(what) -> op[ask use](what) @peek#func_3
        Swap(a, b, now) -> case b {
            None() -> op[ask use](a) @peek#func_4
            Some(c) -> op[addInt](op[ask use](c) @peek#func_5, op[ask use](a) @peek#func_6) @peek#func_7
        }
    }
}

plan(o: Order, a: Item) -> (Cell) {
    op[make Cell Just](op[make Plan](o, 3, op[make Order? Some](op[make Order Give](a) @plan#func_1) @plan#func_2) @plan#func_3) @plan#func_4
}

run(c: Cell) -> (int) {
    case c {
        Just(p) -> case p {
            fields(first, tries, then) -> let (n) = op[ask look](first) @run#func_1 in
            case then {
                None() -> return(op[addInt](n, tries) @run#func_2)
                Some(o) -> return(op[addInt](n, op[direct step](o) @run#func_3) @run#func_4)
            }
        }
    }
}

follow(n: int) -> (int) {
    join {
        loop(i: int, acc: int) = case op[ltInt](i, n) @follow#func_1 {
            false() -> return(acc)
            true() -> jump loop(op[addInt](i, 1) @follow#func_2, case op[ask next](i) @follow#func_3 {
                Ok(o) -> op[addInt](acc, op[direct step](o) @follow#func_4) @follow#func_5
                Err(e) -> op[mulInt](acc, e) @follow#func_6
            })
        }
    } in
    jump loop(0, 1)
}

spin(n: int, o: Order) -> (Order, Way) {
    join {
        loop(i: int, at: Point, w: Way) = case op[ltInt](i, n) @spin#func_1 {
            false() -> return(op[make Order Move](at, w) @spin#func_2, w)
            true() -> let (m) = op[make Order Move](op[make Point](op[field Point y](at) @spin#func_3, i) @spin#func_4, op[direct turn](w) @spin#func_5) @spin#func_6 in
            case m {
                Idle() -> return(op[make Order Idle]() @spin#func_10, w)
                Move(to, way) -> jump loop(op[addInt](i, 1) @spin#func_7, to, way)
                Give(what) -> return(op[make Order Give](what) @spin#func_8, w)
                Swap(a, b, now) -> return(op[make Order Swap](a, b, now) @spin#func_9, w)
            }
        }
    } in
    jump loop(0, op[make Point](1, 2) @spin#func_11, op[make Way UP]() @spin#func_12)
}

mark(k: int, v: int?) -> (int) {
    let (a) = op[swapIn noted](v, k) @mark#func_1 in
    let (w) = case v {
        None() -> op[make int? None]() @mark#func_2
        Some(x) -> op[make int? Some](x) @mark#func_3
    } in
    let (b) = op[swapIn noted](w, 5) @mark#func_4 in
    case b {
        Empty() -> -1
        Full(n) -> n
    }
}

tell(r: Result[Order, int]) -> (Order?) {
    case r {
        Ok(o) -> return(op[make Order? Some](o) @tell#func_1)
        Err(e) -> return(op[make Order? None]() @tell#func_2)
    }
}
