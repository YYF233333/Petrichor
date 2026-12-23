import Problems.Table.Lambda

/-
Examples for `f.bind(...)` (docs/spec 03 §3.3 point 4), in the project and with the parameters of
Problems/Table/Lambda.lean. The functions that they bind are methods of `hero`:

    pub func on_hurt(by: Node) -> int
    pub func far(x: int, y: int = 0) -> void
    pub func many(x: int, ...more: String) -> int
-/

namespace Problems.Table.Bind
open Check Out Types Syntax
open Problems.Table.Walk (Is l int flt str bool intT strT)
open Problems.Table.Engine hiding view go
open Problems.Table.Function
open Problems.Table.Lambda

/-- `e.bind(as)`, whose call is the node 32, and which stands at 30. -/
def bound (e : Expr) (as : List Expr) : Expr := m_ 30 e "bind" as
/-- `hero.m`, at the nodes from 20 on. -/
def method (m : String) : Expr := heros 20 m
/-- The type of `var act = e`. -/
def typeOf (e : Expr) : Option View :=
  match (((body .void (act_ e) (context (act_ e))).run view (params (inputs.map fun _ => none) {})).slot e.id).got with
  | .val t => some t
  | _ => none

/-! ## The one number that is left -/

#guard is .void (act_ (bound (method "far") [nm 40 "x", int 41]))
#guard typeOf (bound (method "far") [nm 40 "x", int 41]) = some (func [] .void)
#guard is .void (act_ (bound (method "on_hurt") [nm 40 "hero"]))
#guard typeOf (bound (method "on_hurt") [nm 40 "hero"]) = some (func [] intT)
#guard typeOf (bound (nm 20 "act") [int 40]) = some (func [] intT)
#guard typeOf (bound (nm 20 "act") []) = some (func [intT] intT)
-- (func(a: String, b: int): return b).bind(1).call("a")
#guard is intT [ret 1 (some (calls 2 (bound (.paren (l 21) (fun_ 10 [par 12 "n" (ty 13 "String"), par 14 "z" (ty 15 "int")] [ret 16 (some (nm 17 "z"))])) [int 40]) [str 7]))]
-- hero.far.bind(1).bind(2).call(), the last before the first
#guard is .void [do_ (calls 2 (m_ 50 (bound (method "far") [int 40]) "bind" [int 41]) [])]
-- What it keeps: the function and then what is bound, in their order. Its own arguments come behind them.
#guard takes (act_ (bound (method "far") [nm 40 "x", int 41])) = ["kept", "kept", "kept"]
#guard takes (act_ (bound (nm 20 "act") [])) = ["kept", "a"]

/-! ## A bound value is converted where it lands -/

def half : Expr := fun_ 10 [par 12 "n" (ty 13 "int"), par 14 "z" (ty 15 "float")] [ret 16 (some (nm 17 "z"))]
#guard typeOf (bound half [nm 40 "x"]) = some (func [intT] (.builtin .float))
#guard is .void (act_ (bound half [nm 40 "x"]))
-- An object of its class as a Node, and one that is counted.
#guard errs .void (act_ (bound (method "on_hurt") [nm 40 "who"])) [("mismatch", 40)]
#guard is .void (act_ (bound (fun_ 10 [par 12 "o" (ty 13 "Object")] [ret 16]) [nm 40 "loot2"]))
-- A literal is made for its parameter: `[]` and `None`.
#guard is .void (act_ (bound (fun_ 10 [par 12 "n" (ty 13 "int" 1)] [ret 16]) [.literal (l 40) .none]))

/-! ## Several numbers -/

-- far.bind(3) can be called with no argument or with one, and far.bind("a") not at all.
#guard typeOf (bound (method "far") [int 40]) = some (func [] .void (opt := [intT]))
#guard is .void (act_ (bound (method "far") [int 40]))
#guard takes (act_ (bound (method "far") [int 40])) = ["kept", "kept", "args"]
#guard is .void (act_ (bound (method "far") [int 40]) [do_ (calls 50 (nm 53 "act") []), do_ (calls 60 (nm 63 "act") [int 64])])
#guard errs .void (act_ (bound (method "far") [str 40])) [("mismatch", 40)]
#guard errs .void (act_ (bound (method "far") [int 40, str 41])) [("mismatch", 41)]
#guard errs .void (act_ (bound (method "far") [int 40, int 41, int 42])) [("bind_lengths", 32)]
#guard errs .void (act_ (bound (method "far") [nm 40 "nowhere"])) [("undeclared", 40)]
-- The tail stays: many.bind("a") takes an int and any number of strings.
#guard run .void (act_ (bound (method "many") [str 40])) = .unwritten ["functions"]
-- Where the place says the number, that is the one.
#guard is .void [do_ (with_ "pressed" "connect" [bound (method "far") [int 40]])]
-- moved brings two numbers, and the second would go to the tail of strings.
#guard errs .void [do_ (with_ "moved" "connect" [bound (method "many") [str 40]])] [("mismatch", 30)]
#guard is .void [do_ (with_ "hurt" "connect" [bound (fun_ 10 [par 12 "n" (ty 13 "Node"), par 14 "z" (ty 15 "float")] [ret 16]) [nm 40 "x"]])]
#guard errs .void [do_ (with_ "moved" "connect" [bound (method "far") [int 40]])] [("mismatch", 30)]
#guard errs .void [do_ (with_ "hurt" "connect" [bound (method "far") [int 40]])] [("mismatch", 30)]
-- To the engine, which cannot say a number.
#guard is .void [do_ (.postfix (l 0) (nm 1 "hero") [dot 2 "tween_callback", call 4 [bound (method "far") [int 40]]])]

end Problems.Table.Bind
