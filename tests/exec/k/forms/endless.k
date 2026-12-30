type Option[T] = { None(), Some(T) }
type Link = (v: int, next: Link?)
request value.drop[Link](Link) take [0] yields releases { done() }
request value.drop[Link?](Link?) take [0] yields releases { done() }
contract f(int) -> (Link) { ok }
contract head(Link) -> (int) { ok }
contract tail(Link) -> (Link?) { ok }
block head rel1 uses [f_1]

f(int) -> (Link) {
start0(x_0: int):
    t_1: Link? = pure make.None()
    t_2: Link = pure make(x_0, t_1)
    end ok(t_2)
}

head(Link) -> (int) {
start0(x_0: Link):
    f_1: int = pure field.v[Link](x_0)
    ask value.drop[Link](x_0) @ℓ {
        done() -> rel1()
    }
rel1():
    end ok(f_1)
}

tail(Link) -> (Link?) {
start0(x_0: Link):
    case x_0 {
        fields(c_3, c_4) -> fields2(c_3, c_4)
    }
out1(r_5: Link?):
    end ok(r_5)
fields2(z_1: int, z_2: Link?):
    jump out1(z_2)
}
