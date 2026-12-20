type C = class
storage s(C): bool
contract f(C) -> () { ok }
block f next1 uses [c_0] facts [@s(c_0)]

f(C) -> () {
start0(c_0: C):
    end ok()
next1():
    end ok()
}
