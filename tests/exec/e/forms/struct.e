type Pose = (x: int, y: int)
contract f(int) -> (int) { ok }

f(x: int) -> (int) {
    op[field Pose y](op[make Pose](x, x) @f#func_1) @f#func_2
}
