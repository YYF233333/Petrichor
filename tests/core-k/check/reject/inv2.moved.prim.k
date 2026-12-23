prim text.length(String) -> int
contract f(String) -> (Empty+String) { ok }

f(String) -> (Empty+String) {
start(a: String):
    x: Empty+String = pure Full(a)
    n: int = pure text.length(a)
    end ok(x)
}
