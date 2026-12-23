import Problems.Table.Lives

/-
Examples for statements (docs/spec 03 §3.2.2, §3.7.1, 02 §2.3.2, 04 §4.3.1) in the project of
Problems/Table/Calls.lean: the errors of a body, code that `Check.Fit` accepts, and the order in
which it lets objects go. The codes of errors are from tests/front/diagnostics.txt.
-/

namespace Problems.Table.Flow
open Check Out Types Syntax Problems.Table.Walk Problems.Table.Calls Problems.Table.Tests

local infixr:60 " ≫ " => Step.seq

/-- The node of the function. -/
def fn : UInt32 := 900

def params (ts : List View) (vs : List (Option Any)) (s : St) : St :=
  ((ts.zip vs).zip names').foldl (init := s) fun s ((t, v), n) =>
    s.declare { decl := { name := w n, kind := .param, node := fn, block := fn }, type := .ok t, constant := .error (.syntax 0), alias := .ok none }
      { empty := .ok false, held := .ok {} } v

/-- The body `ss` of a function that gives a `t`. An error at its end is one at the node 0. -/
def body (t : View) (ss : List Stmt) (c : Cx) : Step :=
  let c := { c with inside := { fn, gives := some (pure t), block := fn } }
  .scope (Check.Walk.stmts c ss) ≫ c.ends ⟨.decl ⟨2, 3⟩, .node 0⟩

def written (ts : List View) (t : View) (m : Cx → Step) : CoreE.EProgram × Option String :=
  let code : Vals (Rows.receiver names main.ty :: ts.map TyN.ty) → W (Val t.ty)
    | .cons self vs => fun w =>
      let s := (m (cx (some ⟨_, self⟩))).run view (params ts (Ways.anys vs) { code := w })
      (nothing t.ty, if t = .void then s.code.stop (.code (.ret [])) else s.code)
  Sample.written code names typeDecls

/-- What becomes of a function with parameters of the types `ts`, and the types of nodes in it. -/
def func (ts : List View) (t : View) (ss : List Stmt) (at_ : List UInt32 := []) : Is × List (Option View) :=
  let s := (body t ss (cx none)).run view (params ts (ts.map fun _ => none) {})
  let types := at_.map fun n => match (s.slot n).got with | .val t | .waits (.val _ t _) => some t | _ => none
  if !(missing s).isEmpty then (.unwritten (missing s).reverse, types)
  else if !s.reports.isEmpty then (.err (errors s), types) else
  match (written ts t (body t ss)).2 with
  | none => (.a t, types)
  | some why => (.unfit why, types)

def is (ts : List View) (t : View) (ss : List Stmt) : Bool := (func ts t ss).1 = .a t
def errs (ts : List View) (t : View) (ss : List Stmt) (es : List (String × UInt32)) : Bool := (func ts t ss).1 = .err es

/-- What it lets go, where its cases take these arms. -/
def lives (ts : List View) (t : View) (ss : List Stmt) (arms : List String) : Except String (List String) :=
  Lives.order (written ts t (body t ss)).1 arms

/-! ## Writing statements -/

def block (n : Nat) (ss : List Stmt) : Block := .present (l n) ss
def var_ (n : Nat) (x : String) (e : Expr) : Stmt := .var (l n) (id x) none false (some e)
def varT (n : Nat) (x : String) (t : TypeExpr) (e : Option Expr := none) : Stmt := .var (l n) (id x) (some t) false e
def const_ (n : Nat) (x : String) (e : Expr) : Stmt := .const (l n) (id x) none false e
def ret (n : Nat) (e : Option Expr := none) : Stmt := .return_ (l n) e
def set_ (n : Nat) (x : String) (e : Expr) : Stmt := .assign (l n) .equal (nm (n + 1) x) e
def do_ (e : Expr) : Stmt := .expr (l 0) e
/-- Its blocks have the nodes `n + 1` and `n + 2`. -/
def if_ (n : Nat) (e : Expr) (yes : List Stmt) (no : Option (List Stmt) := none) : Stmt :=
  .if_ (l n) [.mk (l 0) e (block (n + 1) yes)] (no.map fun ss => .mk (l 0) (block (n + 2) ss))
def a (n : Nat) : Expr := nm n "a"
def b (n : Nat) : Expr := nm n "b"
def eq (n : Nat) (a b : Expr) : Expr := bin n a .equal b
/-- `Main.new(1)` -/
def new (n : Nat) : Expr := .postfix (l n) (nm (n + 1) "Main") [dot (n + 2) "new", call (n + 3) [arg (int (n + 4))]]

/-! ## A value on every way (§3.7.1 point 1) -/

-- var a: Base; return a
#guard errs [] base [varT 1 "a" (ty 2 "Base"), ret 3 (a 4)] [("unassigned", 4)]
-- A type with a default has it (§2.2.3).
#guard is [] intT [varT 1 "a" (ty 2 "int"), ret 3 (a 4)]
#guard is [] (opt main) [varT 1 "a" (ty 2 "Main" 1), ret 3 (a 4)]
-- if z: a = x
#guard errs [base, base, boolT] base [varT 1 "a" (ty 2 "Base"), if_ 10 (z 13) [set_ 14 "a" (x 16)], ret 3 (a 4)] [("unassigned", 4)]
#guard is [base, base, boolT] base [varT 1 "a" (ty 2 "Base"), if_ 10 (z 13) [set_ 14 "a" (x 16)] (some [set_ 17 "a" (y 19)]), ret 3 (a 4)]
#guard is [base, base, boolT] base [varT 1 "a" (ty 2 "Base"), if_ 10 (z 13) [set_ 14 "a" (x 16)] (some [ret 17 (y 19)]), ret 3 (a 4)]
-- With a holding, the place is there from the declaration on.
#guard errs [main, main, boolT] main [varT 1 "a" (ty 2 "Main"), if_ 10 (z 13) [set_ 14 "a" (x 16)], ret 3 (a 4)] [("unassigned", 4)]
#guard is [main, main, boolT] main [varT 1 "a" (ty 2 "Main"), if_ 10 (z 13) [set_ 14 "a" (x 16)] (some [set_ 17 "a" (y 19)]), ret 3 (a 4)]
#guard is [main, main, boolT] main [varT 1 "a" (ty 2 "Main"), if_ 10 (z 13) [set_ 14 "a" (x 16)], ret 3 (y 4)]
-- What a `return` leaves behind is checked with what was known before it.
#guard errs [intT] intT [varT 1 "a" (ty 2 "Base"), ret 3 (x 4), do_ (a 5)] [("unassigned", 5)]
#guard errs [intT] intT [ret 3 (x 4), varT 5 "a" (ty 6 "int") (str 7)] [("mismatch", 7)]
-- if true: return x
#guard is [intT] intT [if_ 10 (bool 13) [ret 14 (x 15)]]
#guard is [intT] intT [varT 1 "a" (ty 2 "Base"), if_ 10 (bool 13) [ret 14 (x 15)], do_ (int 5), ret 6 (x 7)]

/-! ## `return` (§3.2.2) -/

#guard is [intT] intT [ret 1 (x 2)]
#guard is [] .void [ret 1]
#guard is [] .void []
#guard errs [intT] .void [ret 1 (x 2)] [("returns_value", 1)]
#guard errs [] intT [ret 1] [("returns_nothing", 1)]
-- pair(x, x) gives nothing, so there is no value that could be too much.
#guard errs [main] .void [ret 1 (Expr.postfix (l 2) (nm 3 "pair") [call 4 [arg (x 5), arg (x 6)]])] [("no_value", 2)]
#guard errs [boolT] intT [if_ 10 (x 13) [ret 14 (int 15)]] [("no_return", 0)]
#guard is [boolT] intT [if_ 10 (x 13) [ret 14 (int 15)] (some [ret 16 (int 17)])]
#guard errs [boolT] intT [ret 1 (x 2)] [("mismatch", 2)]
#guard is [intT] fltT [ret 1 (x 2)]
-- if x == None: return 0
-- return x
#guard func [opt intT] intT [if_ 10 (isNone 13 (x 15)) [ret 16 (int 17)], ret 18 (x 19)] [19] = (.a intT, [some intT])
#guard func [object, main] main [if_ 10 (is_ 13 (x 14) (ty 15 "Main") true) [ret 16 (y 17)], ret 18 (x 19)] [19] = (.a main, [some main])

/-! ## Names in blocks (§2.3.2) -/

#guard errs [] .void [var_ 1 "a" (int 2), var_ 3 "a" (int 4)] [("duplicate", 3)]
#guard errs [intT] .void [var_ 1 "x" (int 2)] [("duplicate", 1)]
#guard is [intT, boolT] .void [if_ 10 (y 13) [var_ 14 "x" (int 15)]]
-- In its own initializer, a name still means what it did.
#guard func [intT, boolT] .void [if_ 10 (y 13) [var_ 14 "x" (eq 15 (x 17) (int 18)), do_ (x 19)]] [17, 19] = (.a .void, [some intT, some boolT])
-- Behind the block, it means the outer one again.
#guard func [intT, boolT] .void [if_ 10 (y 13) [var_ 14 "x" (str 15)], do_ (x 19)] [19] = (.a .void, [some intT])
#guard errs [] .void [.var (l 1) (id "a") none false none] [("needs_type", 1)]

/-! ## `const` -/

#guard errs [] .void [const_ 1 "a" (int 2), set_ 3 "a" (int 5)] [("not_writable", 4)]
#guard errs [intT] .void [const_ 1 "a" (x 2)] [("not_const", 2)]
-- const a = Base; if y is a: return y
#guard func [base, node] base [const_ 1 "a" (nm 2 "Base"), if_ 10 (is_ 13 (y 14) (ty 15 "a")) [ret 16 (y 17)], ret 18 (x 19)] [17] = (.a base, [some base])

/-! ## `assert` and `breakpoint` (§3.7.1 point 2, §4.1.1) -/

-- assert(x != None): a build for release leaves it out, so nothing is known behind it.
#guard func [opt intT] .void [.assert (l 1) (isSome 2 (x 4)) none, do_ (x 5)] [5] = (.a .void, [some (opt intT)])
-- assert(x == None, x): the message is worked out where the condition does not hold.
#guard func [opt strT] .void [.assert (l 1) (isNone 2 (x 4)) (some (x 5))] [5] = (.a .void, [some strT])
#guard errs [boolT] .void [.assert (l 1) (x 2) (some (int 3))] [("mismatch", 3)]
#guard errs [intT] .void [.assert (l 1) (x 2) none] [("mismatch", 2)]
#guard is [] .void [.breakpoint (l 1)]

/-! ## When objects go (§4.3.1 point 2) -/

def order (r : Except String (List String)) (want : List String) : Bool := Lives.goes r want

-- var a = x; var b = y; a = z. Each has a reference of its own, and so the object of `x` goes last.
#guard order (lives [main, main, main] .void [var_ 1 "a" (x 2), var_ 3 "b" (y 4), set_ 5 "a" (z 7), do_ (Lives.greet 10)] [])
  ["a call", "r1 goes", "it returns", "z goes", "y goes", "x goes"]
-- var a = Main.new(1); var b = Main.new(1); a = Main.new(1); greet("a")
#guard order (lives [] .void [var_ 1 "a" (new 2), var_ 7 "b" (new 8), set_ 13 "a" (new 15), do_ (Lives.greet 20)] [])
  ["a call", "a call", "a call", "r1 goes", "a call", "r4 goes", "r2 goes", "r3 goes", "it returns"]
-- x = Main.new(1).twin: the old object goes at once, and the new one, of which nobody needs more than
-- `twin`, at the end of the statement.
#guard order (lives [main] .void [set_ 1 "x" (.postfix (l 3) (new 4) [dot 9 "twin"]), do_ (Lives.greet 20)] [])
  ["a call", "x goes", "r1 goes", "a call", "r2 goes", "it returns", "a slot goes"]
-- if x: var a = Main.new(1)
-- greet("a")
#guard order (lives [boolT] .void [if_ 10 (x 13) [var_ 1 "a" (new 2)], do_ (Lives.greet 20)] ["true"])
  ["a call", "r1 goes", "a call", "r2 goes", "it returns"]
-- var a = Main.new(1)
-- if x: var b = Main.new(1); return
#guard order (lives [boolT] .void [var_ 1 "a" (new 2), if_ 10 (x 13) [var_ 14 "b" (new 15), ret 20], do_ (Lives.greet 21)] ["true"])
  ["a call", "a call", "r2 goes", "r1 goes", "it returns"]

end Problems.Table.Flow
