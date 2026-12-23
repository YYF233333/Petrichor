import Problems.Table.Calls

/-
Examples for operators, subscripts, and calls that choose among several signatures
(docs/spec 03 §3.2.1, §3.3 point 2, §3.5.1), in the project of `Problems.Table.Calls` with a
few operators and constructors of the engine's `Vector2` and `Color`. `go` works an
expression out and holds its code to `Check.Fit`.
-/

namespace Problems.Table.Operators
open Check Out Types Syntax SyntaxKinds Problems.Table.Walk Problems.Table.Calls
open Front (Fact)

def vec : View := .builtin .vector2
def color : View := .builtin .color
def packed : View := .builtin .packedInt32Array
def fn (ps : List View) (r : View) : Front.HostFunc := { params := ps.map fun t => { name := 0, type := t }, result := r }

/-- The project, and what the engine says of its values. -/
def more : (f : Fact) → f.Ans
  | .operators false op .vector2 =>
    if op = BinaryOp.add.code then [(some vec, vec)]
    else if op = BinaryOp.equal.code || op = BinaryOp.notEqual.code then [(some vec, boolT)]
    else if op = BinaryOp.multiply.code then [(some vec, vec), (some fltT, vec), (some intT, vec)] else []
  | .operators false op .float => if op = BinaryOp.multiply.code then [(some vec, vec)] else []
  | .operators true op .vector2 => if op = UnaryOp.negate.code then [(none, vec)] else []
  | .builtin .vector2 => { (default : Fact.Ans (.builtin .vector2)) with
      create := [fn [] vec, fn [vec] vec, fn [.builtin .vector2i] vec, fn [fltT, fltT] vec], index := some fltT }
  | .builtin .packedInt32Array => { (default : Fact.Ans (.builtin .packedInt32Array)) with
      create := [fn [] packed, fn [packed] packed, fn [.builtin .bareArray] packed] }
  | .builtin .bareArray => { (default : Fact.Ans (.builtin .bareArray)) with create := [fn [] (.builtin .bareArray), fn [packed] (.builtin .bareArray)] }
  | .builtin .bareDict => { (default : Fact.Ans (.builtin .bareDict)) with create := [fn [] (.builtin .bareDict), fn [.builtin .bareDict] (.builtin .bareDict)] }
  | .builtin .color => { (default : Fact.Ans (.builtin .color)) with create := [fn [color, fltT] color, fn [strT, fltT] color, fn [fltT, fltT, fltT] color] }
  -- The engine has functions of these names too, which take any `Variant`.
  | .global n => if n = Front.Word.min || n = Front.Word.clamp then [.utility (fn [.variant, .variant, .variant] .variant)] else Calls.fact (.global n)
  | f => Calls.fact f

def view : Front.DeclView := ⟨more, Calls.item⟩

def go (e : Expr) (goal : Option View := none) : Is := Calls.go e goal (v := view)

/-- `a op b`, at the nodes 0, 1 and 2. -/
def op (o : BinaryOp) (a b : Expr) : Expr := .binary (l 0) a [(o, b)]
def ints (n : Nat) : Expr := .array (l n) [int (n + 1)]
def vector (n : Nat) (as : List Expr) : Expr := .postfix (l n) (nm (n + 1) "Vector2") [call (n + 2) (as.map arg)]
def dir : View := .enum_ (.script ⟨2, 19⟩) []
def up (n : Nat) : Expr := .postfix (l n) (nm (n + 1) "Dir") [dot (n + 2) "Up"]

/-! ## Numbers, texts, enums (§3.5.1) -/

#guard go (op .add (int 1) (int 2)) = .a intT
#guard go (op .add (int 1) (flt 2)) = .a fltT
#guard go (op .divide (int 1) (int 2)) = .a intT
#guard go (op .less (int 1) (flt 2)) = .a boolT
#guard go (op .equal (int 1) (flt 2)) = .a boolT
#guard go (op .add (str 1) (str 2)) = .a strT
#guard go (op .bitAnd (int 1) (flt 2)) = .err [("no_operator", 0)]
#guard go (op .add (int 1) (str 2)) = .err [("no_operator", 0)]
#guard go (op .equal (bool 1) (int 2)) = .err [("no_operator", 0)]
#guard go (.binary (l 0) (int 1) [(.add, int 2), (.subtract, flt 3)]) = .a fltT
#guard go (.binary (l 0) (int 1) [(.add, int 2), (.subtract, str 3)]) = .err [("no_operator", 0)]
#guard go (.unary (l 0) .negate (int 1)) = .a intT
#guard go (.unary (l 0) .negate (.literal (l 1) .twoTo63)) = .a intT
#guard go (.unary (l 0) .bitNot (flt 1)) = .err [("no_unary", 0)]
-- An enum without fields counts as its number, and equals only a case of its own.
#guard go (op .add (up 1) (flt 5)) = .a fltT
#guard go (op .equal (up 1) (int 5)) = .a boolT
#guard go (op .equal (up 1) (up 5)) = .a boolT
#guard go (.unary (l 0) .negate (up 1)) = .a intT
-- One mistake, one error.
#guard go (op .add (nm 1 "nowhere") (int 2)) = .err [("undeclared", 1)]

/-! ## Objects, structs, optional values -/

#guard go (op .equal (nm 1 "twin") (.self (l 2))) = .a boolT
#guard go (op .equal (nm 1 "other") (nm 2 "twin")) = .a boolT
#guard go (op .less (nm 1 "twin") (nm 2 "twin")) = .err [("no_operator", 0)]
#guard go (op .equal (.array (l 1) [int 2]) (.array (l 3) [int 4])) = .a boolT
#guard go (op .equal (nm 1 "maybe") (int 2)) = .a boolT
#guard go (op .equal (nm 1 "maybe") (str 2)) = .err [("no_operator", 0)]

/-! ## A literal takes the type of the other side (§3.2.1) -/

#guard go (op .equal (nm 1 "floats") (ints 2)) = .a boolT
#guard go (op .equal (.array (l 1) []) (nm 2 "floats")) = .a boolT
#guard go (op .equal (nm 1 "floats") (.array (l 2) [str 3])) = .err [("mismatch", 3)]
#guard go (op .add (nm 1 "floats") (.array (l 2) [])) = .a (.array fltT)
#guard go (op .add (nm 1 "floats") (ints 2)) = .a (.array fltT)
#guard go (op .equal (nm 1 "any") (.array (l 2) [int 3, flt 4])) = .a boolT
#guard go (op .equal (nm 1 "some") (.array (l 2) [])) = .a boolT
#guard go (op .equal (.array (l 1) []) (.array (l 2) [])) = .err [("untyped", 1), ("untyped", 2)]

/-! ## Layers of `Option`, and `Variant` -/

def opt (n : Nat) (e : Expr) : Expr := .ternary (l n) [(e, bool (n + 1))] (null (n + 2))
def place (n : Nat) : Expr := .postfix (l n) (nm (n + 1) "Pos") [call (n + 2) [named (n + 3) "x" (int (n + 4))]]
#guard go (op .equal (nm 1 "maybe") (flt 2)) = .a boolT
#guard go (op .notEqual (opt 1 (nm 4 "maybe")) (int 5)) = .a boolT
#guard go (op .equal (nm 1 "maybe") (opt 2 (flt 5))) = .a boolT
#guard go (op .equal (nm 1 "any") (int 2)) = .a boolT
#guard go (op .equal (nm 1 "any") (nm 2 "maybe")) = .a boolT
#guard go (op .equal (nm 1 "any") (up 2)) = .a boolT
#guard go (op .equal (nm 1 "any") (place 2)) = .err [("no_operator", 0)]
#guard go (op .equal (nm 1 "any") (nm 2 "any")) = .a boolT
#guard go (op .equal (place 1) (place 6)) = .a boolT
#guard go (op .equal (nm 1 "target") (nm 2 "other")) = .a boolT
#guard go (op .less (nm 1 "any") (int 2)) = .err [("no_operator", 0)]

/-! ## `in` (§3.2.4) -/

def items (n : Nat) (es : List Expr) : Expr := .array (l n) es
#guard go (op .in_ (int 1) (nm 2 "floats")) = .a boolT
#guard go (op .notIn (int 1) (nm 2 "floats")) = .a boolT
#guard go (op .in_ (str 1) (nm 2 "floats")) = .err [("no_operator", 0)]
#guard go (op .in_ (nm 1 "other") (nm 2 "twins")) = .a boolT
#guard go (op .in_ (str 1) (nm 2 "ages")) = .a boolT
#guard go (op .in_ (int 1) (nm 2 "ages")) = .err [("mismatch", 1)]
#guard go (op .in_ (str 1) (nm 2 "name")) = .a boolT
#guard go (op .in_ (str 1) (nm 2 "other")) = .a boolT
#guard go (op .in_ (int 1) (int 2)) = .err [("no_operator", 0)]
#guard go (op .in_ (nm 1 "any") (items 2 [int 3, str 4, null 5])) = .a boolT
#guard go (op .in_ (int 1) (items 2 [])) = .a boolT
#guard go (op .in_ (int 1) (items 2 [int 3, null 4])) = .err [("no_operator", 4)]
#guard go (op .notIn (up 1) (items 5 [up 6, int 9])) = .a boolT
#guard go (op .in_ (int 1) (items 2 [int 3, str 4])) = .err [("no_operator", 4)]
#guard go (op .in_ (nm 1 "floats") (items 2 [nm 3 "floats", items 4 [int 5], items 6 []])) = .a boolT
#guard go (op .in_ (int 1) (items 2 [nm 3 "nowhere"])) = .err [("undeclared", 3)]

/-! ## `%` on texts -/

#guard go (op .modulo (int 1) (int 2)) = .a intT
#guard go (op .modulo (str 1) (int 2)) = .a strT
#guard go (op .modulo (str 1) (place 2)) = .a strT
#guard go (op .modulo (str 1) (nm 2 "twin")) = .a strT
#guard go (op .modulo (str 1) (up 2)) = .a strT
#guard go (op .modulo (str 1) (nm 2 "floats")) = .a strT
#guard go (op .modulo (str 1) (items 2 [int 3, up 5, nm 8 "maybe", nm 9 "any", place 10])) = .a strT
#guard go (op .modulo (str 1) (items 2 [])) = .a strT
#guard go (op .modulo (str 1) (items 2 [null 3])) = .err [("untyped", 3)]
#guard go (op .modulo (str 1) (vector 2 [flt 5, flt 6])) = .a strT
#guard go (.binary (l 0) (str 1) [(.modulo, int 2), (.modulo, int 3)]) = .a strT

/-! ## The engine's operators -/

#guard go (op .add (vector 1 [flt 4, flt 5]) (vector 6 [flt 9, flt 10])) = .a vec
#guard go (op .multiply (vector 1 [flt 4, flt 5]) (int 6)) = .a vec
#guard go (op .multiply (flt 1) (vector 2 [flt 5, flt 6])) = .a vec
#guard go (op .add (vector 1 [flt 4, flt 5]) (int 6)) = .err [("no_operator", 0)]
#guard go (op .notEqual (vector 1 [flt 4, flt 5]) (vector 6 [flt 9, flt 10])) = .a boolT
#guard go (.unary (l 0) .negate (vector 1 [flt 4, flt 5])) = .a vec

/-! ## Choosing (§3.3 point 2) -/

#guard go (vector 0 [int 3, flt 4]) = .a vec
#guard go (vector 0 []) = .a vec
#guard go (vector 0 [vector 3 [int 6, int 7]]) = .a vec
#guard go (vector 0 [str 3, flt 4]) = .err [("overload", 2)]
#guard go (vector 0 [flt 3]) = .err [("overload", 2)]
#guard go (.postfix (l 0) (nm 1 "Color") [call 2 [arg (str 3), arg (int 4)]]) = .a color
#guard go (.postfix (l 0) (nm 1 "min") [call 2 [arg (int 3), arg (int 4)]]) = .a intT
#guard go (.postfix (l 0) (nm 1 "min") [call 2 [arg (int 3), arg (flt 4)]]) = .a fltT
#guard go (.postfix (l 0) (nm 1 "min") [call 2 [arg (str 3), arg (flt 4)]]) = .err [("overload", 2)]
#guard go (.postfix (l 0) (nm 1 "abs") [call 2 [arg (int 3)]]) = .a intT
#guard go (.postfix (l 0) (nm 1 "clamp") [call 2 [arg (int 3), arg (flt 4), arg (int 5)]]) = .a fltT
-- An argument with an error of its own makes no second one.
#guard go (.postfix (l 0) (nm 1 "min") [call 2 [arg (nm 3 "nowhere"), arg (flt 4)]]) = .err [("undeclared", 3)]

/-! ## Types that the arguments tell (§3.5.4) -/

/-- `name(args)`, at the nodes 0, 1 and 2. -/
def on (name : String) (as : List Expr) : Expr := .postfix (l 0) (nm 1 name) [call 2 (as.map arg)]
/-- `name.m(args)`, at the nodes 0 to 3. -/
def meth (name m : String) (as : List Expr) : Expr := .postfix (l 0) (nm 1 name) [dot 2 m, call 3 (as.map arg)]
def on2 (n : Nat) (name : String) (as : List Expr) : Expr := .postfix (l n) (nm (n + 1) name) [call (n + 2) (as.map arg)]
/-- Nothing is wrong with it, but it gives no value. -/
def none_ : Is := .err [("no_value", 0)]

#guard go (on "str" [int 3, nm 4 "maybe", place 5]) = .a strT
#guard go (on "str" [up 3]) = .a strT
#guard go (on "print" [items 3 [int 4, flt 5]]) = none_
#guard go (on "print" []) = none_
#guard go (on "str" [null 3]) = .err [("untyped", 3)]
#guard go (on "str" [items 3 []]) = .err [("untyped", 3)]
#guard go (on "str" [.postfix (l 3) (nm 4 "print") [call 5 []]]) = .err [("no_value", 3)]
#guard go (on "Variant" [int 3]) = .a .variant
#guard go (on "Variant" [place 3]) = .a .variant
#guard go (on "Array" [nm 3 "floats"]) = .a (.builtin .bareArray)
#guard go (meth "floats" "append_array" [nm 4 "floats"]) = none_
#guard go (meth "floats" "append_array" [items 4 [int 5]]) = none_
#guard go (meth "floats" "append_array" [items 4 [str 5]]) = .err [("mismatch", 3)]
#guard go (meth "floats" "append_array" [items 4 []]) = .err [("untyped", 4)]
-- A bare array gives items that are tested one by one.
#guard go (meth "floats" "append_array" [on2 4 "Array" [nm 7 "floats"]]) = none_
#guard go (on "len" [items 3 [int 4, int 5]]) = .a intT
#guard go (on "len" [items 3 []]) = .err [("untyped", 3)]
#guard go (on "PackedInt32Array" [items 3 [int 4, int 5]]) = .a packed
-- What a `Variant` holds decides, and is found out when it runs (§3.1.2).
#guard go (on "PackedInt32Array" [on2 3 "Variant" [int 6]]) = .a packed
#guard go (on "Array" [on2 3 "Variant" [int 6]]) = .a (.builtin .bareArray)
#guard go (on "Dictionary" [on2 3 "Variant" [int 6]]) = .a (.builtin .bareDict)
#guard go (on "Array" [on2 3 "PackedInt32Array" [items 6 [int 7]]]) = .a (.builtin .bareArray)
#guard go (on "PackedInt32Array" [items 3 []]) = .a packed
#guard go (on "PackedInt32Array" [items 3 [str 4]]) = .err [("mismatch", 4)]
#guard go (on "Dictionary" []) = .a (.builtin .bareDict)
#guard go (meth "floats" "has" [int 4]) = .a boolT
#guard go (meth "floats" "has" [str 4]) = .err [("no_operator", 3)]
#guard go (meth "twins" "has" [nm 4 "other"]) = .a boolT
#guard go (meth "maybe" "unwrap_or" [int 4]) = .a intT
#guard go (meth "maybe" "ok_or" [str 4]) = .a (.result intT strT)
#guard go (meth "ages" "get" [str 4]) = .a (.option intT)

/-! ## Subscripts -/

#guard go (.postfix (l 0) (nm 1 "floats") [.subscript (l 2) (int 3)]) = .a fltT
#guard go (.postfix (l 0) (nm 1 "floats") [.subscript (l 2) (up 3)]) = .a fltT
#guard go (.postfix (l 0) (nm 1 "floats") [.subscript (l 2) (str 3)]) = .err [("mismatch", 3)]
#guard go (.postfix (l 0) (nm 1 "ages") [.subscript (l 2) (str 3)]) = .a intT
#guard go (.postfix (l 0) (nm 1 "name") [.subscript (l 2) (int 3)]) = .a strT
#guard go (.postfix (l 0) (nm 1 "twins") [.subscript (l 2) (int 3), dot 4 "greet", call 5 [arg (str 6)]]) = .a strT
#guard go (.postfix (l 0) (.paren (l 1) (vector 2 [flt 5, flt 6])) [.subscript (l 7) (int 8)]) = .a fltT
#guard go (.postfix (l 0) (nm 1 "other") [.subscript (l 2) (int 3)]) = .err [("not_iterable", 1)]
#guard go (.postfix (l 0) (nm 1 "any") [.subscript (l 2) (int 3)]) = .err [("not_iterable", 1)]

/-! ## What looks for an item compares it by `==` (§3.2.4) -/

/-- `[...].m(as)` at the node 0, whose call is the node 41. -/
def looks (es : List Expr) (m : String) (as : List Expr) : Expr := .postfix (l 0) (.array (l 40) es) [dot 42 m, call 41 (as.map arg)]

-- Each item of a literal by itself, so they need no common type.
#guard go (looks [int 3, str 4, nm 5 "any"] "has" [nm 6 "any"]) = .a boolT
#guard go (looks [int 3, flt 4] "find" [int 5]) = .a intT
#guard go (looks [int 3, flt 4] "find" [int 5, int 6]) = .a intT
#guard go (looks [int 3, flt 4] "rfind" [int 5, int 6]) = .a intT
#guard go (looks [int 3, flt 4] "count" [int 5]) = .a intT
#guard go (looks [int 3, str 4] "erase" [nm 5 "any"]) = none_
#guard go (looks [] "rfind" [str 5, int 6]) = .a intT
#guard go (looks [int 3, str 4] "has" [int 5]) = .err [("no_operator", 4)]
#guard go (looks [int 3] "find" [int 5, str 6]) = .err [("mismatch", 6)]
#guard go (looks [int 3, null 4] "has" [int 5]) = .err [("no_operator", 4)]
#guard go (looks [null 3, nm 4 "maybe"] "has" [null 5]) = .a boolT
-- What is looked for keeps its type, and a literal gets that of the items.
#guard go (meth "floats" "has" [int 4]) = .a boolT
#guard go (meth "floats" "has" [nm 4 "any"]) = .a boolT
#guard go (meth "floats" "has" [str 4]) = .err [("no_operator", 3)]
#guard go (.postfix (l 0) (on2 1 "PackedInt32Array" [items 5 [int 6]]) [dot 7 "find", call 8 [arg (flt 9), arg (int 10)]]) = .a intT
#guard go (.postfix (l 0) (on2 1 "PackedInt32Array" [items 5 [int 6]]) [dot 7 "count", call 8 [arg (str 9)]]) = .err [("no_operator", 8)]
#guard go (op .in_ (flt 2) (on2 3 "PackedInt32Array" [items 6 [int 7]])) = .a boolT
def bare (n : Nat) : Expr := on2 n "Array" [items (n + 4) []]
#guard go (op .in_ (int 2) (bare 3)) = .a boolT
#guard go (op .notIn (nm 2 "any") (bare 3)) = .a boolT
#guard go (op .less (on2 1 "PackedInt32Array" [items 5 [int 6]]) (on2 7 "PackedInt32Array" [items 11 [int 12]])) = .a boolT
#guard go (op .greaterEqual (on2 1 "PackedStringArray" [items 5 []]) (items 7 [str 8])) = .a boolT
#guard go (op .less (on2 1 "PackedColorArray" [items 5 []]) (on2 7 "PackedColorArray" [items 11 []])) = .err [("no_operator", 0)]
#guard go (op .less (bare 1) (bare 7)) = .err [("no_operator", 0)]
#guard go (op .in_ (int 2) (str 3)) = .err [("mismatch", 2)]
#guard go (op .in_ (null 2) (.array (l 3) [null 4])) = .a boolT

end Problems.Table.Operators
