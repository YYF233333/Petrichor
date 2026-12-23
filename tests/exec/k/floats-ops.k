prim addFloat(float, float) -> float
prim subFloat(float, float) -> float
prim mulFloat(float, float) -> float
prim divFloat(float, float) -> float
prim negFloat(float) -> float
prim eqFloat(float, float) -> bool
prim ltFloat(float, float) -> bool
prim leFloat(float, float) -> bool
prim eqIntFloat(int, float) -> bool
prim ltIntFloat(int, float) -> bool
prim ltFloatInt(float, int) -> bool
prim leIntFloat(int, float) -> bool
prim leFloatInt(float, int) -> bool
prim floatOfInt(int) -> float
prim float32(float) -> float
prim floatFitsInt(float) -> bool
prim intOfFloat(float) -> int pre floatFitsInt(#0) else FloatToInt
contract addFloat(float, float) -> (float) { ok }
contract subFloat(float, float) -> (float) { ok }
contract mulFloat(float, float) -> (float) { ok }
contract divFloat(float, float) -> (float) { ok }
contract negFloat(float) -> (float) { ok }
contract eqFloat(float, float) -> (bool) { ok }
contract ltFloat(float, float) -> (bool) { ok }
contract leFloat(float, float) -> (bool) { ok }
contract eqIntFloat(int, float) -> (bool) { ok }
contract ltIntFloat(int, float) -> (bool) { ok }
contract ltFloatInt(float, int) -> (bool) { ok }
contract leIntFloat(int, float) -> (bool) { ok }
contract leFloatInt(float, int) -> (bool) { ok }
contract floatOfInt(int) -> (float) { ok }
contract float32(float) -> (float) { ok }
contract floatFitsInt(float) -> (bool) { ok }
contract intOfFloat(float) -> (int) { ok }

addFloat(float, float) -> (float) {
start(a: float, b: float):
    r: float = pure addFloat(a, b)
    end ok(r)
}

subFloat(float, float) -> (float) {
start(a: float, b: float):
    r: float = pure subFloat(a, b)
    end ok(r)
}

mulFloat(float, float) -> (float) {
start(a: float, b: float):
    r: float = pure mulFloat(a, b)
    end ok(r)
}

divFloat(float, float) -> (float) {
start(a: float, b: float):
    r: float = pure divFloat(a, b)
    end ok(r)
}

negFloat(float) -> (float) {
start(a: float):
    r: float = pure negFloat(a)
    end ok(r)
}

eqFloat(float, float) -> (bool) {
start(a: float, b: float):
    r: bool = pure eqFloat(a, b)
    end ok(r)
}

ltFloat(float, float) -> (bool) {
start(a: float, b: float):
    r: bool = pure ltFloat(a, b)
    end ok(r)
}

leFloat(float, float) -> (bool) {
start(a: float, b: float):
    r: bool = pure leFloat(a, b)
    end ok(r)
}

eqIntFloat(int, float) -> (bool) {
start(a: int, b: float):
    r: bool = pure eqIntFloat(a, b)
    end ok(r)
}

ltIntFloat(int, float) -> (bool) {
start(a: int, b: float):
    r: bool = pure ltIntFloat(a, b)
    end ok(r)
}

ltFloatInt(float, int) -> (bool) {
start(a: float, b: int):
    r: bool = pure ltFloatInt(a, b)
    end ok(r)
}

leIntFloat(int, float) -> (bool) {
start(a: int, b: float):
    r: bool = pure leIntFloat(a, b)
    end ok(r)
}

leFloatInt(float, int) -> (bool) {
start(a: float, b: int):
    r: bool = pure leFloatInt(a, b)
    end ok(r)
}

floatOfInt(int) -> (float) {
start(a: int):
    r: float = pure floatOfInt(a)
    end ok(r)
}

float32(float) -> (float) {
start(a: float):
    r: float = pure float32(a)
    end ok(r)
}

floatFitsInt(float) -> (bool) {
start(a: float):
    r: bool = pure floatFitsInt(a)
    end ok(r)
}

intOfFloat(float) -> (int) {
start(a: float):
    r: int = pure intOfFloat(a)
    end ok(r)
}
