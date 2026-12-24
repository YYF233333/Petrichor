/-
Sources put through `entry`, with a reading and without: what is accepted, what is refused, and that a wrong reading never counts against
the source.
-/
import Meaning.Entry

namespace Meaning.Filled

/-- What became of a source, without its places and its program. -/
inductive Became where
  | taken
  | illegal (rules : List String)
  | unsettled (forms : List String)
  | misread (lines : List Nat)
  | rejected (rules : List String)
  deriving BEq, Repr

def become (source : String) (reading : Option String := none) : Became :=
  match entry [{ path := "t.pet", bytes := source.toUTF8, reading }] with
  | .accepted _ => .taken
  | .illegal why => .illegal (why.map (·.what))
  | .unsettled forms => .unsettled (forms.map (·.what))
  | .misread _ _ lines => .misread lines
  | .rejected why => .rejected (why.map (·.what))

def hits := "var hp: int = 3\n\nfunc hit(n: int) -> int:\n\thp -= n\n\tvar k := (n + 1) * 2.0\n\treturn hp\n"
def right := "4: hp -= n\n  `hp` is hp : int\n6: return hp\n  `hp` is hp : int\n"
/-- With claims about the line between the two. -/
def more (claims : String) : String := right.replace "6:" ("5: var k := (n + 1) * 2.0\n" ++ claims ++ "6:")

#guard become hits (some right) == .taken
#guard become hits (some (more "  `k` : float\n  `n` is n at 3 : int\n  `n + 1` : int => float\n")) == .taken
-- What the trees do not say.
#guard become hits (some (right.replace "`hp` is hp : int\n6" "`hp` is hp : float\n6")) == .misread [2]
#guard become hits (some (more "  `n + 1` : int\n")) == .misread [4] && become hits (some (more "  `n` is n at 4\n")) == .misread [4]
-- What is not about this source, by the line of the reading.
#guard become hits (some "4: hp -= k\n") == .misread [1] && become hits (some (right.replace "is hp" "is mp")) == .misread [2]
-- A name need not be said: it is looked up. Without a reading the functions answer for fewer forms, and one without a claim is none.
#guard become hits (some "6: return hp\n  `hp` : int\n") == .taken && become hits == .unsettled ["a member that is no function", "the name hp"]
#guard become hits (some "") == become hits && become hits (some "# nothing\n4: hp -= n\n") == become hits
-- One way to say it: all in one claim, a conversion always and only where there is one, no type for what is only written or called, and none that a comparison
-- would convert to.
#guard become hits (some (right ++ "  `hp` : int\n")) == .misread [5]
#guard become hits (some (more "  `n + 1` : int => int\n")) == .misread [4] && become hits (some (more "  `(n + 1) * 2.0` : float => float\n")) == .misread [4]
def writes := "func f(a: int) -> bool:\n\tvar x := 1.0\n\tx = a\n\tvar ns := [1]\n\tns[0] = a\n\tns[0] += a\n\tf(a)\n\treturn a < x and a == x\n"
def writesWith (line : Nat) (text claims : String) := become writes (some s!"{line}: {text}\n{claims}")
#guard writesWith 3 "x = a" "  `x` is x at 2\n  `a` : int => float\n" == .taken && writesWith 3 "x = a" "  `x` is x at 2 : float\n" == .misread [2]
#guard writesWith 5 "ns[0] = a" "  `ns` is ns at 4 : Array[int]\n  `0` : int\n" == .taken && writesWith 5 "ns[0] = a" "  `ns[0]` : int\n" == .misread [2]
#guard writesWith 6 "ns[0] += a" "  `ns[0]` : int\n" == .taken && writesWith 7 "f(a)" "  `f` is f\n" == .taken && writesWith 7 "f(a)" "  `f` is f : void\n" == .misread [2]
#guard writesWith 8 "return a < x and a == x" "  `a`#1 : int\n  `x`#1 : float\n  `a`#2 : int\n" == .taken
#guard writesWith 8 "return a < x and a == x" "  `a`#1 : int => float\n" == .misread [2]
def points := "struct P:\n\tvar x: int\n\tvar at: Inner.Q\n\nclass Inner:\n\tstruct Q:\n\t\tvar n: float = 1.0\n\tvar ps: Array[P] = []\n\tfunc add(p: P) -> int:\n\t\tps.append(p)\n\t\treturn ps[0].x + ps.size()\n\nfunc go(i: Inner) -> void:\n\tvar d := {a = 1}\n\tprint(i.add(P(x = 1, at = Inner.Q())), str(d.a), len(i.ps))\n"
#guard become points (some "15: print(i.add(P(x = 1, at = Inner.Q())), str(d.a), len(i.ps))\n  `P` is type P\n  `Inner.Q` is type Inner.Q\n  `P(x = 1, at = Inner.Q())` : P\n  `i.add` is Inner.add\n  `d.a` is key a : int\n  `len` is len\n  `i.ps` is Inner.ps : Array[P]\n") == .taken
#guard become points (some "15: print(i.add(P(x = 1, at = Inner.Q())), str(d.a), len(i.ps))\n  `len` is str\n") matches .misread []
-- What has to be said: the type of a variable of the class that has none.
def count := "var n := 1\n\nfunc go() -> int:\n\treturn n\n"
#guard become count (some "4: return n\n  `n` is n\n") == .unsettled ["the type of n", "the name n"] && become count (some "1: var n := 1\n  `n` : int\n") == .taken


-- §2.1.1.3 A base that the slice does not have: the verifier refuses nothing and leaves the class out.
def farBase := "extends Sprite2D\n\nfunc f() -> void:\n\tpass\n"
#guard become farBase (some "1: extends Sprite2D\n  `Sprite2D` is type Sprite2D\n") matches .unsettled _

-- §3.5.1a The same source with claims and without. Only without any it is the source that is refused.
def adds := "func f() -> int:\n\treturn 1 + \"a\"\n"
#guard become adds == .illegal ["3.5.1a"] && become adds (some "") == .illegal ["3.5.1a"]
  && become adds (some "2: return 1 + \"a\"\n  `1` : int\n") == .misread []
-- §2.2.1 §2.2.2a What the verifier alone looks at: the functions have an answer for all of it, and the only one that there can be breaks a rule. With a form that
-- the proofs do not cover, as `class_name`, the same is said of the candidate alone.
def twoOf (name body : String) := s!"func {name}() -> void:\n\t{body}\n\nfunc {name}() -> void:\n\tpass\n"
#guard become (twoOf "f" "print(1)") == .illegal ["2.2.1"] && become ("class_name T\n\n" ++ twoOf "f" "var x := 1") == .rejected ["2.2.1"]
#guard become ("@reflect\n" ++ twoOf "f" "pass") == .illegal ["2.2.1"] && become "@reflect @reflect\nfunc f() -> void:\n\tpass\n" == .illegal ["2.5", "2.5"]
#guard become "func free() -> void:\n\tpass\n" == .illegal ["2.2.2a"]
-- §2.3.2 §3.2.1a §3.2.2a §3.5.5.3 §3.7.1.1 What no program for a function with variables can do.
def body (lines : List String) := become ("func f(a: int) -> void:\n" ++ String.join (lines.map (s!"\t{·}\n")))
#guard body ["var x := a", "x = 2", "x += a", "var y: float = x", "y -= x", "var z: int", "print(x, y, z)"] == .taken
#guard body ["var x := 1", "var x := 2"] == .illegal ["2.3.2"] && body ["var x := print(1)"] == .illegal ["3.2.2a"] && body ["var x := None"] == .illegal ["3.2.1g1"]
#guard body ["var x := 1", "x = \"a\""] == .illegal ["3.1.1"] && body ["var x := 1", "x += \"a\""] == .illegal ["3.5.5.3"] && body ["a += None"] == .illegal ["3.2.1g1"]
-- §3.5.1c §3.5.1e2 The clause that says so: `~` takes whole numbers alone, and `None` has no order.
#guard body ["print(~1.0)"] == .illegal ["3.5.1c"] && ["x < None", "None >= x", "[] < None"].all fun e => body ["var x: int? = 1", s!"print({e})"] == .illegal ["3.5.1e2"]
-- §3.2.1h §3.2.1h1 §3.2.3 §3.5.1e1 A new array or dictionary is built for its place, or by what it has.
#guard body ["var xs: Array[float] = [1, a]", "xs += [2]", "var d := {a = [1], b = []}", "d = {}", "d = {\"a\": [a]}", "print([1] == xs, {} == d, xs)"] == .taken
#guard body ["var xs := []"] == .illegal ["3.2.3"] && body ["var xs := [1, \"a\"]"] == .illegal ["3.2.3"] && body ["var xs: Array[int] = [1, \"a\"]"] == .illegal ["3.1.1"]
#guard body ["var n: int = [1]"] == .illegal ["3.2.1h1"] && body ["var d: Dictionary[int, int] = {a = 1}"] == .illegal ["3.2.1h1"] && body ["print(-[1])"] == .illegal ["3.5.1a"]
-- No type is `void` within another one, and a variable is not there in its own first value.
#guard body ["var n: Dictionary[int, void]"] matches .illegal _ && body ["var x: int = x"] matches .unsettled _
-- A reading that makes a legal source wrong.
def twice := "func f(xs: Array[int]) -> int:\n\treturn xs.size() + 1\n"
#guard become twice (some "2: return xs.size() + 1\n  `xs.size` is Array.size\n") == .taken
#guard become twice (some "2: return xs.size() + 1\n  `xs.size` is Array.append\n") == .misread [2]

-- §3.2.1h1 §3.5.1 What was refused once and runs: a new array behind `in` or `%` is not built for what stands before it.
#guard ["2 == 2 in [true]", "\"%d-%s\" % [1, \"a\"]", "1 in [2]"].all fun e => become s!"func f() -> void:\n\tprint({e})\n" matches .unsettled _
#guard become "func f(s: String) -> void:\n\ts %= [1]\n" matches .unsettled _
-- §3.2.2c The engine says what the parameter of a function takes that it calls. A function of any other name has nothing to go by.
#guard become "func _notification(what) -> void:\n\tpass\n" matches .unsettled _ && become "func notify(what) -> void:\n\tpass\n" == .illegal ["3.2.2c"]
-- §3.5.1d The left side of `and` can change what the right one reads. It was refused once: `x > 1` alone has no row for an `int?`.
#guard ["x != None and x > 1", "x == None or x > 1", "\"%s\" % None"].all fun e => become s!"func f(x: int?) -> void:\n\tprint({e})\n" matches .unsettled _
#guard become "func f(x: int?, b: bool) -> void:\n\tprint(b and x > 1)\n" == .illegal ["3.5.1e3"]

/-! ## Several files -/

def unit (reading : Option String) : Text := { path := "unit.pet", bytes := "class_name Unit\npub var hp := 3\n".toUTF8, reading }
def user (reading : Option String) (body : String) : Text := { path := "user.pet", bytes := s!"func f(u: Unit) -> int:\n\treturn {body}\n".toUTF8, reading }
-- Each reading is about its own file, and is held against the trees of that one.
#guard entry [unit (some "2: pub var hp := 3\n  `hp` : int\n"), user (some "2: return u.hp\n  `u.hp` is Unit.hp : int\n") "u.hp"] matches .accepted _
#guard entry [unit (some "2: pub var hp := 3\n  `hp` : int\n"), user (some "2: return u.hp\n  `u.hp` is Unit.hp : float\n") "u.hp"] matches .misread _ 1 [2]
-- Chapter 1 refuses the second file, at its last byte.
#guard entry [unit none, user none "("] matches .illegal [⟨_, 1, _, _⟩]

end Meaning.Filled
