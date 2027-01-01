type Option[T] = { None(), Some(T) }
type Link = (v: int, next: Link?)
request value.drop[Link](Link) take [0] yields releases { done() }
request value.drop[Link?](Link?) take [0] yields releases { done() }
contract f(int) -> (Link) { ok }

f(int) -> (Link) {
start0(x_0: int):
    t_1: Link? = pure make.None()
    t_2: Link = pure make(x_0, t_1)
    end ok(t_2)
}
