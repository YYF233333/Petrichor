type Object = class
type RefCounted = class extends Object
type Node = class extends Object
type Item = (x: int, y: int)
type Pair = (left: Item, right: Node)
type Kept = { No(), Yes(RefCounted, n: int) }
type Task[R] = class
type Tree = (kid: Task[Tree], n: int)
prim pair.of(Item, Node) -> Pair
prim same[Pair](Pair, Pair) -> bool
storage cell[Pair](Node): Pair
storage cell[int](Node): int
request value.copy[Pair](Pair) { done(Pair) }
request value.copy[Kept](Kept) { done(Kept) }
request take(Tree) { done() }
contract f(Node, Item) -> (bool, Pair) { ok }
contract kinds() -> (Type[Pair], Type[int]) { ok }
contract keep(Kept, Tree) -> (Kept) { ok }

f(Node, Item) -> (bool, Pair) {
start(node: Node, item: Item):
    pair: Pair = pure pair.of(item, node)
    old: Empty+Pair = swap cell[Pair](node, Full(pair))
    n: Empty+int = load cell[int](node)
    ask value.copy[Pair](pair) @f#func_1 {
        done(p) -> next(p)
    }
next(copied: Pair):
    b: bool = pure same[Pair](pair, copied)
    end ok(b, copied)
}

kinds() -> (Type[Pair], Type[int]) {
start():
    a: Type[Pair] = pure type()
    b: Type[int] = pure type()
    end ok(a, b)
}

keep(Kept, Tree) -> (Kept) {
start(k: Kept, t: Tree):
    ask take(t) @keep#func_1 {
        done() -> next()
    }
next():
    ask value.copy[Kept](k) @keep#func_2 {
        done(p) -> last(p)
    }
last(c: Kept):
    end ok(c)
}
