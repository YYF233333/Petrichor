type Option[T] = { None(), Some(T) }
type Item = class
type Point = (x: int, y: int)
type Named = (name: Item, at: Point)
type Mark = ()
storage pos(Item): Point empty SlotEmpty
storage who(Item): Named empty SlotEmpty
storage last(Item): Item? empty SlotEmpty
storage mark(Item): Mark empty SlotEmpty
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request release(Item) take [0] releases { reply() }
request drop_named(Named) take [0] releases { reply() }
request copy(Item) borrow [0] { done(Item) }
request use(Item) borrow [0] { used(int) }
request look(Item, Item) borrow [0, 1] { seen(int) }
contract shift(&Item, int) -> (int) { ok fault }
contract name(&Item) -> (Item) { ok fault }
contract size(&Item) -> (int) { ok fault }
contract latest(&Item) -> (int) { ok fault }
contract rename(&Item, Item) -> () { ok fault }
contract keep(&Item) -> (int) { ok fault }
contract marked(&Item, Mark) -> (Mark) { ok fault }
contract either(&Item, bool) -> (int) { ok fault }
contract settle(&Item, bool) -> (int) { ok fault }
contract total(&Item, int) -> (int) { ok fault }

shift(self: &Item, dx: int) -> (int) {
    let (p) = op[load pos](self) @shift#func_1 in
    let (old) = op[swapIn pos](self, op[make Point](op[addInt](op[field Point x](p) @shift#func_2, dx) @shift#func_3, op[field Point y](p) @shift#func_4) @shift#func_5) @shift#func_6 in
    op[field Point y](p) @shift#func_7
}

name(self: &Item) -> (Item) {
    op[ask copy](op[field Named name](op[load who](self) @name#func_1) @name#func_2) @name#func_3
}

size(self: &Item) -> (int) {
    let (w) = op[load who](self) @size#func_1 in
    let (n) = op[field Point y](op[field Named at](w) @size#func_2) @size#func_3 in
    op[addInt](op[ask use](op[field Named name](w) @size#func_4) @size#func_5, n) @size#func_6
}

latest(self: &Item) -> (int) {
    case op[load last](self) @latest#func_1 {
        None() -> 0
        Some(x) -> op[ask look](x, op[field Named name](op[load who](self) @latest#func_2) @latest#func_3) @latest#func_4
    }
}

rename(self: &Item, new: Item) -> () {
    scope s {
        let (old) = op[swapIn who](self, op[make Named](new, op[make Point](0, 0) @rename#func_1) @rename#func_2) @rename#func_3 in
        values()
    }
}

keep(self: &Item) -> (int) {
    scope s {
        let (x) = op[ask copy](op[field Named name](op[load who](self) @keep#func_1) @keep#func_2) @keep#func_3 in
        let (n) = op[ask use](x) @keep#func_4 in
        op[addInt](n, op[ask use](x) @keep#func_5) @keep#func_6
    }
}

marked(self: &Item, m: Mark) -> (Mark) {
    let (old) = op[swapIn mark](self, m) @marked#func_1 in
    op[load mark](self) @marked#func_2
}

either(self: &Item, b: bool) -> (int) {
    let (w) = op[load who](self) @either#func_1 in
    let (n) = case b {
        true() -> scope s {
            op[addInt](1, 2) @either#func_2
        }
        false() -> return(0)
    } in
    op[addInt](n, op[ask use](op[field Named name](w) @either#func_3) @either#func_4) @either#func_5
}

settle(self: &Item, b: bool) -> (int) {
    let (w) = op[load who](self) @settle#func_1 in
    let (n) = case b {
        true() -> op[ask use](op[field Named name](w) @settle#func_2) @settle#func_3
        false() -> 0
    } in
    op[addInt](n, op[field Point x](op[field Named at](op[load who](self) @settle#func_4) @settle#func_5) @settle#func_6) @settle#func_7
}

total(self: &Item, k: int) -> (int) {
    let (w) = op[load who](self) @total#func_1 in
    join {
        loop(i: int, acc: int) = case op[ltInt](i, k) @total#func_2 {
            false() -> return(acc)
            true() -> let (v) = op[load who](self) @total#func_3 in
            jump loop(op[addInt](i, 1) @total#func_4, op[addInt](acc, op[ask use](op[field Named name](v) @total#func_5) @total#func_6) @total#func_7)
        }
    } in
    jump loop(0, op[ask use](op[field Named name](w) @total#func_8) @total#func_9)
}
