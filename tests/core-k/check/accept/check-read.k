type C = class
storage s(C): int
storage live(C): bool ro
contract f(C) -> (bool) { ok }

f(C) -> (bool) {
start0(c_0: C):
    ok_1: bool = check @live(c_0)
    end ok(ok_1)
}
