type Object = class
type script.A = class extends Object bound
request func.method.script.A.self.plus(script.A) borrow [0] enters script.A.self.plus { made(func(int) -> int) }
contract script.A.self.plus(Ctx, script.A, int) -> (int) slot delta 1 { ok fault stop }
contract method(script.A) -> (func(int) -> int) { ok }

method(script.A) -> (func(int) -> int) {
start(self: script.A):
    ask func.method.script.A.self.plus(self) @method#func_1 {
        made(f_) -> done(f_)
    }
done(f: func(int) -> int):
    end ok(f)
}
