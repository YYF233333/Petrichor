/-
What a tree may leave out, and what it may not: an item with something that the slice does not have
goes, with its reason, and the program is not accepted then. An item without one stays, or its
absence is the breach `left out`.
-/
import Meaning.Refused

namespace Meaning.LeftOut
open Types (Ty)
open Meaning.Trial (B node)
open Meaning.Refused (Claims source mirror func var const class_ struct print act call nm ty num two ident id text int script)

/-- The report on the program `files` where the trees leave out the items with the places `out` in the first file, and have
the rest by the claims `k`. -/
def report (k : Claims) (files : List (List (B Syntax.Item))) (out : List Nat := []) : Report :=
  let sources := files.map source
  let nodes := (sources.head?.map (·.node.parts)).getD []
  let shorter := sources.zipIdx.map fun (s, i) => if i != 0 then s else { s with root := match s.root with
    | .file l is => .file l ((is.zipIdx.filter fun (_, j) => !out.contains j).map (·.1))
    | r => r }
  let p := mirror k shorter
  let left := out.filterMap fun j => nodes[j]?.map fun n => (⟨.node n.id, ⟨0, 0⟩, "a check"⟩ : Outside)
  let files := p.files.zipIdx.map fun (f, i) => if i == 0 then { f with outside := left } else f
  Program.report { p with files } sources

/-- Refused by the rule `left out` alone. -/
def stays (r : Report) : Bool := r.breaches.map (·.rule) == ["left out"]
/-- The same where the rest has claims that `mirror` cannot make, as the type of a dictionary. -/
def staysToo (r : Report) : Bool := r.breaches.any (·.rule == "left out")
/-- Outside for these reasons, with no breach. -/
def goes (r : Report) (whys : List String) : Bool := r.breaches.isEmpty && !r.accepted && r.outside.map (·.why) == whys

/-! ## Names of types -/

def noun := "a constant that stands for a type"
def s := struct "S" [("a", ty "int")]
def inner := class_ (some "Inner") []
def f (body : List (B Syntax.Stmt)) (params : List (String × B Syntax.TypeExpr) := []) (name := "f") : B Syntax.Item :=
  func name params (ty "void") body
def types : Claims := { Refused.types with value := Refused.static }

-- §2.3.3c: a constant for a class, a struct, a type of the language or another such constant, and what is of its type.
#guard goes (report types [[s, const "D" (nm "S")]] [1]) [noun]
#guard goes (report types [[inner, const "D" (nm "Inner")]] [1]) [noun]
#guard goes (report types [[const "D" (nm "Timer")]] [0]) [noun]
#guard goes (report types [[s, const "E" (nm "D"), const "D" (nm "S")]] [1, 2]) [noun, noun]
#guard goes (report types [[s, const "D" (nm "S"), f [] [("a", ty "D")]]] [1, 2]) [noun, "the type D"]
#guard goes (report types [[inner, const "D" (nm "Inner"), f [act (nm "D")]]] [1, 2]) [noun, noun]
-- A constant with a value stays, also where something else has the name of a type.
#guard stays (report types [[const "D" (num 1)]] [0])
#guard stays (report types [[const "a" (num 1), const "D" (nm "a")]] [1])
#guard stays (report types [[class_ (some "Other") [const "D" (num 1)], s, const "D" (nm "S"), f [print (nm "D")]]] [2, 3])

/-! ## Functions that are not called -/

-- §3.3.3
#guard goes (report types [[f [], f [print (nm "f")] [] "g"]] [1]) ["a function that is not called"]
#guard goes (report types [[f [], f [act do return .postfix (← node) (.self (← node)) [.member (← node) (ident "f")]] [] "g"]] [1])
  ["a function that is not called"]
#guard stays (report types [[f [], f [act (call "f")] [] "g"]] [1])
-- A parameter with the name of a function is a value.
#guard stays (report types [[f [], f [print (nm "f")] [("f", ty "int")] "g"]] [1])

/-! ## Packed arrays and texts -/

def packed (a : B Syntax.Expr) : B Syntax.Stmt := print (call "PackedInt32Array" [a])
def array (es : List (B Syntax.Expr)) : B Syntax.Expr := do return .array (← node) (← es.mapM fun e => e)
def at_ (e i : B Syntax.Expr) : B Syntax.Expr := do return .postfix (← node) (← e) [.subscript (← node) (← i)]

-- §3.5.3c §4.5.1a
#guard goes (report types [[Refused.x, f [packed (nm "x")]]] [1]) ["PackedInt32Array of something else than an array literal"]
#guard goes (report types [[f [print (call "PackedInt32Array")]]] [0]) ["PackedInt32Array of something else than an array literal"]
#guard stays (report types [[f [packed (array [num 1])]]] [0])
#guard goes (report types [[f [print (at_ (Trial.quoted "abc") (num 0))]]] [0]) ["a character of a text"]
#guard stays (report types [[Refused.x, f [print (at_ (nm "x") (num 0))]]] [1])
-- The reason is the first thing that is outside, and not a name of the item itself.
#guard goes (report types [[f [Refused.act (call "f"), print (nm "a"), print (at_ (Trial.quoted "abc") (num 0))] [("a", ty "int")]]] [0])
  ["a character of a text"]

-- §2.6.3.2e: whether `make` means one function in `other` depends on the file's class, which is of `Base` and has a `make` that is left out.
def below (body : B Syntax.Expr) : List (B Syntax.Item) :=
  [Refused.extends_ "Base", class_ (some "Base") [Refused.one, Refused.gives "other" Refused.make_], Refused.gives "make" body]
#guard goes (report Refused.family [below (at_ (Trial.quoted "abc") (num 0))] [2]) ["a character of a text", "what it names or makes is outside"]
#guard (report Refused.family [below (num 2)]).breaches.map (·.rule) == ["2.6.3.2e"]

/-! ## Keys behind a dot -/

def dotted (e : B Syntax.Expr) (xs : List String) : B Syntax.Expr := do
  return .postfix (← node) (← e) (← xs.mapM fun x => do return .member (← node) (ident x))
/-- `Dictionary[String, t]` or `Array[t]`. -/
def generic (s : String) (args : List (B Syntax.TypeExpr)) : B Syntax.TypeExpr := do
  let (loc, part) := (← node, ← node)
  return .path (.mk loc (.mk part (id s) (← args.mapM fun a => a)) [] none) 0
def table (t : B Syntax.TypeExpr := ty "int") := generic "Dictionary" [ty "String", t]
def entry (v : B Syntax.Expr) : B Syntax.Expr := do
  return .dict (← node) [.named (← node) "k" (← v)]
def uses (e : B Syntax.Expr) (params : List (String × B Syntax.TypeExpr) := []) := f [print e] params "g"

-- §3.5.5 §4.5.1a: `d.c` with a dictionary before the dot is no reason, however the dictionary comes there.
#guard stays (report types [[uses (dotted (nm "d") ["c"]) [("d", table)]]] [0])
#guard staysToo (report types [[var "d" (some table) none, uses (dotted (nm "d") ["c"])]] [1])
#guard staysToo (report types [[var "d" none (some (entry (num 1))), uses (dotted (nm "d") ["c"])]] [1])
#guard stays (report types [[f [return .var (← node) (ident "d") none true (some (← entry (num 1))), print (dotted (nm "d") ["c"])]]] [0])
#guard stays (report types [[uses (dotted (nm "d") ["a", "c"]) [("d", table table)]]] [0])
#guard stays (report types [[uses (dotted (at_ (nm "d") (num 0)) ["c"]) [("d", generic "Array" [table])]]] [0])
#guard staysToo (report types [[func "make" [] table [], uses (dotted (call "make") ["c"])]] [1])
#guard staysToo (report types [[class_ (some "Inner") [var "d" (some table) none false], uses (dotted (nm "a") ["d", "c"]) [("a", ty "Inner")]]] [1])
-- Also where the key has the name of a member of the engine, or of a function.
#guard stays (report types [[uses (dotted (nm "d") ["position"]) [("d", table)]]] [0])
#guard stays (report types [[f [], uses (dotted (nm "d") ["f"]) [("d", table)]]] [1])
-- Where the source does not tell what stands before the dot, there is no reason either.
#guard stays (report types [[uses (dotted (two .add (nm "a") (num 1)) ["c"]) [("a", ty "Variant")]]] [0])
-- What names something that is left out has a reason: a signal of a class, of an object, and of the class itself.
def sig : B Syntax.Item := do return .signal (← node) none false (ident "sig") none
#guard goes (report types [[class_ (some "Inner") [], uses (dotted (nm "a") ["sig"]) [("a", ty "Inner")]]] [1])
  ["the member sig, which nothing declares"]
#guard goes (report types [[sig, uses (dotted (do return .self (← node)) ["sig"])]] [0, 1]) ["a signal", "the member sig, which nothing declares"]
#guard goes (report types [[uses (dotted (nm "a") ["paused"]) [("a", ty "Timer")]]] [0]) ["the engine's member paused"]
#guard goes (report types [[uses (dotted (nm "a") ["origin"]) [("a", ty "Timer")]]] [0]) ["the engine's member origin"]
#guard goes (report types [[class_ (some "Inner") [], uses (dotted (do
  return .postfix (← node) (← nm "Inner") [.member (← node) (ident "new"), .call (← node) []]) ["sig"])]] [1]) ["the member sig, which nothing declares"]

-- A parameter hides a variable of the class.
#guard goes (report types [[class_ (some "Inner") [], var "a" none (some (num 1)), uses (dotted (nm "a") ["sig"]) [("a", ty "Inner")]]] [2])
  ["the member sig, which nothing declares"]

/-! ## What a declaration tells of a text and of an object -/

def remainder (a : B Syntax.Expr) : B Syntax.Expr := two .modulo a (num 4)
#guard goes (report types [[var "s" none (some (Trial.quoted "a %s")), uses (remainder (nm "s"))]] [1]) ["a format"]
#guard goes (report types [[uses (remainder (nm "s")) [("s", ty "String")]]] [0]) ["a format"]
#guard stays (report types [[uses (remainder (nm "s")) [("s", ty "int")]]] [0])
#guard goes (report types [[uses (at_ (nm "s") (num 0)) [("s", ty "String")]]] [0]) ["a character of a text"]
#guard stays (report types [[uses (at_ (nm "s") (num 0)) [("s", generic "Array" [ty "int"])]]] [0])
def duplicates (e : B Syntax.Expr) : B Syntax.Expr := do
  return .postfix (← node) (← e) [.member (← node) (ident "duplicate"), .call (← node) []]
#guard goes (report types [[uses (duplicates do return .self (← node))]] [0]) ["the method duplicate"]
-- Not where the program has such a method itself, on this class or on another one.
#guard stays (report types [[func "duplicate" [] (ty "int") [Trial.give (num 1)] false, uses (duplicates do return .self (← node))]] [1])
#guard stays (report types [[class_ (some "Inner") [func "duplicate" [] (ty "int") [Trial.give (num 1)] false], uses (duplicates do
  return .postfix (← node) (← nm "Inner") [.member (← node) (ident "new"), .call (← node) []])]] [1])
#guard stays (report types [[uses (duplicates (nm "s")) [("s", generic "Array" [ty "int"])]]] [0])

/-! ## What the engine calls by itself -/

-- §2.2.2 §6.3.2.1c
#guard ["_ready", "_process", "_notification", "_get"].all fun x => goes (report types [[f [] [] x]] [0]) [s!"the engine calls {x}"]
#guard stays (report types [[f [] [] "_own"]] [0])

/-! ## The class of a file -/

def extends_ (s : String) : B Syntax.Item := do
  let l ← node
  match ← ty s with
  | .path p _ => return .extends_ ⟨l, .path p⟩
  | _ => return .pass l
def engine (names : List String) : Claims := { types with
  type := fun s => if names.contains s then (.cls (.engine (id s)), .cls (.engine (id s)) []) else types.type s }

-- §2.1.1.3: one that comes from a class of the engine outside of the slice. All that stands in it depends on that.
#guard goes (report (engine ["Node2D"]) [[extends_ "Node2D", Refused.x]]) ["the type Node2D"]
#guard (report (engine ["Node2D"]) [[extends_ "Node2D", Refused.x]]).compared == 0
#guard (report (engine ["Timer"]) [[extends_ "Timer", Refused.x]]).accepted
-- Whatever the tree says of such a class, it is not taken. Nor is one of which nothing is known: it could be an autoload (02 2.3.3c).
#guard goes (report { types with type := fun _ => (.cls (.engine (id "Timer")), .cls (.engine (id "Timer")) []) } [[extends_ "Node2D"]]) ["the type Node2D"]
#guard goes (report (engine ["Resource2"]) [[extends_ "Resource2"]]) ["the type Resource2"]
-- An inner class is an item, and goes as one.
#guard goes (report types [[class_ (some "Inner") [] (some (ty "Node2D"))]] [0]) ["the type Node2D"]
-- §2.5a: an annotation at the head of the file is an item too.
#guard goes (report types [[(do return .annotation (.mk (← node) (ident "tool") true [])), Refused.x]] [0]) ["an annotation"]

-- What names a class that is left out, also where that is the only type of the program.
def u := class_ (some "U") [var "hp" none (some (num 1)) false] (some (ty "Node2D"))
def hp : B Syntax.Expr := do
  return .postfix (← node) (← nm "make") [.call (← node) [], .member (← node) (ident "hp")]
def users := [u, func "make" [] (ty "U") [Trial.give do
    return .postfix (← node) (← nm "U") [.member (← node) (ident "new"), .call (← node) []]], f [print hp]]
#guard goes (report types [users] [0, 1, 2]) ["the type Node2D", "the type U", "the name make"]
-- The same for a variable and a function, but not where another one by the name is there.
def far := var "a" (some (ty "Node2D")) none
#guard goes (report types [[far, f [print (nm "a")]]] [0, 1]) ["the type Node2D", "the name a"]
#guard stays (report types [[far, f [print (nm "a")] [("a", ty "int")]]] [0, 1])
#guard goes (report types [[f [print (nm "x")], f [act (call "f")] [] "g", f [act (call "g")] [] "make"]] [0, 1, 2])
  ["the name x", "the name f", "the name g"]

/-! ## Where a breach stands -/

-- §1.5: an operator is found by the node of its chain, `1 + true`.
def sum := [f [print (two .add (num 1) (do return .literal (← node) (.bool true)))]]
#guard match (report types [sum]).breaches.find? (·.rule == "3.5.1a") with
  | some b => (source sum).node.has b.node && b.node != 0
  | none => false

/-! ## `==` with layers of `T?` -/

/-- `var a: int?` or `int`, by the layers, `var b` in the same way, and `print(a == b)` with the operands as `to`. -/
def equal (a b : Nat) (to : Ty) (op : SyntaxKinds.BinaryOp := .equal) : List String :=
  let opt (n : Nat) : B Syntax.TypeExpr := do
    match ← ty "int" with
    | .path p _ => return .path p (.ofNat n)
    | t => return t
  let of (n : Nat) : Ty := (List.range n).foldl (fun t _ => .option t) int
  let k : Claims := { types with
    value := fun s l => .read (.static l .bare ⟨⟨0, 0⟩, id s⟩) (of (if s == "a" then a else b)), binary := fun _ _ _ => (to, .builtin .bool) }
  (report k [[var "a" (some (opt a)) none, var "b" (some (opt b)) (some (num 1)), f [print (two op (nm "a") (nm "b"))]]]).breaches.map (·.rule)
-- §3.5.1e2: the one with fewer layers gets as many as the other one.
#guard equal 0 0 int == [] && equal 1 1 (.option int) == [] && equal 1 0 (.option int) == [] && equal 0 1 (.option int) == []
#guard equal 2 0 (.option (.option int)) == [] && equal 1 0 (.option int) .notEqual == []
-- Not fewer and not more, and `<` wraps nothing.
#guard !(equal 1 0 int).isEmpty && !(equal 1 0 (.option (.option int))).isEmpty && !(equal 0 0 (.option int)).isEmpty
#guard !(equal 1 0 (.option int) .less).isEmpty && equal 1 1 (.option int) .less == []

end Meaning.LeftOut
