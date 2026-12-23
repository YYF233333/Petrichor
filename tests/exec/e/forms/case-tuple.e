contract f((int, int)) -> (int) { ok }

f(p: (int, int)) -> (int) {
    case p {
        fields(a, b) -> op[addInt](a, b) @f#func_1
    }
}
