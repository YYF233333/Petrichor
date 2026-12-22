type Object = class
type RefCounted = class extends Object
type Item = class extends RefCounted bound
request value.drop[Item](Item) take [0] releases { done() }
request value.copy[Item](Item) borrow [0] { done(Item) }
request lendtake(Item, Item) take [1] borrow [0] { done(int) }
request takelend(Item, Item) take [0] borrow [1] { done(int) }
request recv(Unowned[Item], Item) take [1] { done(int) }
request recv2(Item, Unowned[Item]) take [0] { done(int) }
request hit(Unowned[Item]) yields { done(int) }
contract f(Item) -> (int) delta 0 { ok fault }
contract g(&Item) -> (int) delta 0 { ok fault }

f(x: Item) -> (int) {
    return(op[ask recv](op[view Unowned[Item]](x) @f#func_1, op[ask value.copy[Item]](x) @f#func_1) @f#func_1)
}
