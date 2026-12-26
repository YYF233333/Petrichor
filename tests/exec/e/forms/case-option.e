type Option[T] = { None(), Some(T) }
type Item = class
request release(Item) take [0] releases { reply() }
request release_maybe(Item?) take [0] releases { reply() }
contract f(Item?) -> (int) { ok }

f(x: Item?) -> (int) {
    case x {
        None() -> return(0)
        Some(y) -> return(1)
    }
}
