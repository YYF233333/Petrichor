type Thing = class
type Item = class extends Thing
request release(Item) take [0] releases { reply() }
contract f(Item) -> (Thing) { ok }

f(o: Item) -> (Thing) {
    op[view Thing](o) @f#func_1
}
