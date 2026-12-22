type Object = class
type Item = class extends Object
request release(Item) take [0] releases { reply() }
contract f(Item) -> (Object) { ok }

f(o: Item) -> (Object) {
    op[view Object](o) @f#func_1
}
