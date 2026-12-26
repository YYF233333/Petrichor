type Option[T] = { None(), Some(T) }
type Link = (v: int, next: Link?)
contract f(int) -> (int) { ok }

f(x: int) -> (int) {
    op[field Link v](op[make Link](x, op[make Link? None]() @f#func_1) @f#func_2) @f#func_3
}
