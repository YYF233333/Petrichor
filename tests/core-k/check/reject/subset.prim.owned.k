prim text.join(String, String) -> String
request drop(String) take [0] releases { done() }
contract f(String, String) -> (String) { ok }

f(String, String) -> (String) {
start(a: String, b: String):
    c: String = pure text.join(a, b)
    ask drop(a) @f#func_1 {
        done() -> next()
    }
next():
    end ok(c)
}
