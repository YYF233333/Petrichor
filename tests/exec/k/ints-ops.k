prim posmodInt(int, int) -> int pre divisorOk(#1) else IntDivByZero
prim powInt(int, int) -> int pre powOk(#0, #1) else IntPowNegative
prim bitNot(int) -> int
prim bitAnd(int, int) -> int
prim bitOr(int, int) -> int
prim bitXor(int, int) -> int
prim shiftLeft(int, int) -> int pre shiftOk(#1) else ShiftRange
prim shiftRight(int, int) -> int pre shiftOk(#1) else ShiftRange
prim wrapInt32(int) -> int
prim wrapUint8(int) -> int
prim indexFrom(int, int) -> int
prim rangeHas(int, int, int) -> bool
prim fitsInt(int, int, int) -> bool
prim shiftOk(int) -> bool
prim powOk(int, int) -> bool
prim inRange(int, int) -> bool
prim insertOk(int, int) -> bool
contract posmodInt(int, int) -> (int) { ok }
contract powInt(int, int) -> (int) { ok }
contract bitNot(int) -> (int) { ok }
contract bitAnd(int, int) -> (int) { ok }
contract bitOr(int, int) -> (int) { ok }
contract bitXor(int, int) -> (int) { ok }
contract shiftLeft(int, int) -> (int) { ok }
contract shiftRight(int, int) -> (int) { ok }
contract wrapInt32(int) -> (int) { ok }
contract wrapUint8(int) -> (int) { ok }
contract indexFrom(int, int) -> (int) { ok }
contract rangeHas(int, int, int) -> (bool) { ok }
contract fitsInt(int, int, int) -> (bool) { ok }
contract shiftOk(int) -> (bool) { ok }
contract powOk(int, int) -> (bool) { ok }
contract inRange(int, int) -> (bool) { ok }
contract insertOk(int, int) -> (bool) { ok }

posmodInt(int, int) -> (int) {
start(a: int, b: int):
    r: int = pure posmodInt(a, b)
    end ok(r)
}

powInt(int, int) -> (int) {
start(a: int, b: int):
    r: int = pure powInt(a, b)
    end ok(r)
}

bitNot(int) -> (int) {
start(a: int):
    r: int = pure bitNot(a)
    end ok(r)
}

bitAnd(int, int) -> (int) {
start(a: int, b: int):
    r: int = pure bitAnd(a, b)
    end ok(r)
}

bitOr(int, int) -> (int) {
start(a: int, b: int):
    r: int = pure bitOr(a, b)
    end ok(r)
}

bitXor(int, int) -> (int) {
start(a: int, b: int):
    r: int = pure bitXor(a, b)
    end ok(r)
}

shiftLeft(int, int) -> (int) {
start(a: int, b: int):
    r: int = pure shiftLeft(a, b)
    end ok(r)
}

shiftRight(int, int) -> (int) {
start(a: int, b: int):
    r: int = pure shiftRight(a, b)
    end ok(r)
}

wrapInt32(int) -> (int) {
start(a: int):
    r: int = pure wrapInt32(a)
    end ok(r)
}

wrapUint8(int) -> (int) {
start(a: int):
    r: int = pure wrapUint8(a)
    end ok(r)
}

indexFrom(int, int) -> (int) {
start(a: int, b: int):
    r: int = pure indexFrom(a, b)
    end ok(r)
}

rangeHas(int, int, int) -> (bool) {
start(a: int, b: int, c: int):
    r: bool = pure rangeHas(a, b, c)
    end ok(r)
}

fitsInt(int, int, int) -> (bool) {
start(a: int, b: int, c: int):
    r: bool = pure fitsInt(a, b, c)
    end ok(r)
}

shiftOk(int) -> (bool) {
start(a: int):
    r: bool = pure shiftOk(a)
    end ok(r)
}

powOk(int, int) -> (bool) {
start(a: int, b: int):
    r: bool = pure powOk(a, b)
    end ok(r)
}

inRange(int, int) -> (bool) {
start(a: int, b: int):
    r: bool = pure inRange(a, b)
    end ok(r)
}

insertOk(int, int) -> (bool) {
start(a: int, b: int):
    r: bool = pure insertOk(a, b)
    end ok(r)
}
