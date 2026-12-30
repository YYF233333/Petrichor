type Option[T] = { None(), Some(T) }
type Link = (v: int, next: Link?)
request value.drop[Link](Link) take [0] yields releases { done() }
request value.drop[Link?](Link?) take [0] yields releases { done() }
contract f(int) -> (Link) { ok }
contract head(Link) -> (int) { ok }
contract tail(Link) -> (Link?) { ok }

f(x: int) -> (Link) {
    op[make Link](x, op[make Link? None]() @f#func_1) @f#func_2
}

head(x: Link) -> (int) {
    op[field Link v](x) @head#func_1
}

tail(x: Link) -> (Link?) {
    case x {
        fields(n, next) -> next
    }
}
