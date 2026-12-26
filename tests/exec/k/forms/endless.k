type Option[T] = { None(), Some(T) }
type Link = (v: int, next: Link?)
contract f(int) -> (int) { ok }

f(int) -> (int) {
start0(x_0: int):
    t_1: Link? = pure make.None()
    t_2: Link = pure make(x_0, t_1)
    f_3: int = pure field.v[Link](t_2)
    end ok(f_3)
}
