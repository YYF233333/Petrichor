type C = class
storage b(C): bool
storage t(C): int pre @b(#0) else Gone
contract f(C) -> () { ok }

f(C) -> () {
start0(c_0: C):
    end ok()
}
