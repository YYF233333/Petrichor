type Pose = (x: int, y: int)
contract f(int) -> (int) { ok }

f(int) -> (int) {
start0(x_0: int):
    t_1: Pose = pure make(x_0, x_0)
    f_2: int = pure field.y[Pose](t_1)
    end ok(f_2)
}
