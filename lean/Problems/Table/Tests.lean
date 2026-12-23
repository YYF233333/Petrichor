import Problems.Table.Calls
import Problems.Table.Ways

/-
Examples for values with two exits (docs/spec 03 §3.1.3, §3.7.1) in the project of
Problems/Table/Calls.lean: what comes out, what a local is known to be on each way, and code
that `Check.Fit` accepts. The codes of errors are from tests/front/diagnostics.txt.

A program is made of steps. Its parameters are the locals `x`, `y`, `z`, `a`, `b`, and it gives
back `y`.
-/

namespace Problems.Table.Tests
open Check Out Types Syntax Problems.Table.Walk Problems.Table.Calls
open Test (exits)


local infixr:60 " ≫ " => Step.seq

def names' : List String := ["x", "y", "z", "a", "b"]

def params : List View → List String → List (Option Any) → St → St
  | t :: ts, n :: ns, v :: vs, s =>
    params ts ns vs <| s.declare
      { decl := { name := w n, kind := .param, node := 0 }, type := .ok t, constant := .error (.syntax 0), alias := .ok none }
      { empty := .ok false, held := .ok {} } v
  | _, _, _, s => s

def cx (self : Option Any) : Cx := context ⟨2, 3⟩ main self

def missing (s : St) : List String :=
  s.reports.filterMap fun d => match d.issue with | .internal m => (m.splitOn ": not written yet").head? | _ => none

def errors (s : St) : List (String × UInt32) :=
  (s.reports.map fun d => (d.issue.code, match d.at_ with
    | .code ⟨_, .node n⟩ | .code ⟨_, .name n⟩ | .code ⟨_, .operator n _⟩ => n | _ => 999)).mergeSort (·.2 ≤ ·.2)

/-- The code of the program `m`, and why it does not keep the rules, if it does not. -/
def written (ts : List View) (m : Cx → Step) : CoreE.EProgram × Option String :=
  let y := ts.getD 1 .void
  let code : Vals (Rows.receiver names main.ty :: ts.map TyN.ty) → W (Val y.ty)
    | .cons self vs => fun w =>
      let s := (m (cx (some ⟨_, self⟩))).run view (params ts names' (Ways.anys vs) { code := w })
      match (s.flow.vals.getD 1 none).bind fun v => v.2.checked y.ty with
      | some v => (v, s.code)
      | none => (nothing y.ty, s.code.stop (.code (.gap (.syntax 1) [])))
  Sample.written code names typeDecls

def program (ts : List View) (m : Cx → Step) : CoreE.EProgram := (written ts m).1

/-- What becomes of the program `m`, and the types of the nodes `at_` in it. -/
def prog (ts : List View) (m : Cx → Step) (at_ : List UInt32 := []) : Is × List (Option View) :=
  let s := (m (cx none)).run view (params ts names' (ts.map fun _ => none) {})
  let types := at_.map fun n => match (s.slot n).got with | .val t | .waits (.val _ t _) => some t | _ => none
  if !(missing s).isEmpty then (.unwritten (missing s).reverse, types)
  else if !s.reports.isEmpty then (.err (errors s), types) else
  match (written ts m).2 with
  | none => (.a (ts.getD 1 .void), types)
  | some why => (.unfit why, types)

/-- `if e: yes else: no`, at the node `n`. -/
def when_ (n : Nat) (e : Expr) (yes : Cx → Step := fun _ => .stay) (no : Cx → Step := fun _ => .stay) (c : Cx) : Step :=
  let after : Way := ⟨.ofNat n, .after⟩
  let (t, f) := exits e.id
  c.region after (c.region f (c.region t (Walk.expr c e (some (t, f))) ≫ yes c ≫ .leave after) ≫ no c ≫ .leave after)

/-- `x = e`, for the `x`-th parameter, of the type `t`. -/
def set (x : LocalId) (t : View) (e : Expr) (c : Cx) : Step :=
  c.statement e.id (.seq (c.valueFor e.id (pure (some t)) (Walk.expr c e)) (.assign c.N x (names'.getD x "") e.id (c.loc e.id)))

/-- The expression alone. -/
def run (e : Expr) (c : Cx) : Step := .alone (c.loc e.id) (c.valueFor e.id (pure none) (Walk.expr c e))

def then_ (m k : Cx → Step) (c : Cx) : Step := m c ≫ k c

def x (n : Nat) : Expr := nm n "x"
def y (n : Nat) : Expr := nm n "y"
def z (n : Nat) : Expr := nm n "z"

def bin (n : Nat) (a : Expr) (op : SyntaxKinds.BinaryOp) (b : Expr) : Expr := .binary (l n) a [(op, b)]
def isNone (n : Nat) (e : Expr) : Expr := bin n e .equal (null (n + 1))
def isSome (n : Nat) (e : Expr) : Expr := bin n e .notEqual (null (n + 1))
def not_ (n : Nat) (e : Expr) : Expr := .unary (l n) .not e

/-- A written type: a name with `?` behind it. Its node is `n`. -/
def ty (n : Nat) (s : String) (options : UInt8 := 0) : TypeExpr := .path (.mk (l n) (.mk (l n) (w s) []) [] none) options
def is_ (n : Nat) (e : Expr) (t : TypeExpr) (negated : Bool := false) : Expr := .typeTest (l n) negated e t
def as_ (n : Nat) (e : Expr) (t : TypeExpr) : Expr := .cast (l n) e t

def opt (t : View) : View := .option t
def object : View := .cls (engine "Object") []
def node : View := .cls (engine "Node") []
def child : View := .cls (.script ⟨3, 0⟩) []

/-! ## `== None` (§3.7.1 point 2) -/

-- if x != None: y = x
#guard prog [opt intT, intT] (when_ 1 (isSome 10 (x 12)) (set 1 intT (x 20))) [12, 20] = (.a intT, [some (opt intT), some intT])
-- if x == None: pass else: y = x
#guard prog [opt intT, intT] (when_ 1 (isNone 10 (x 12)) (no := set 1 intT (x 20))) [20] = (.a intT, [some intT])
-- if not (None == x): y = x
#guard prog [opt intT, intT] (when_ 1 (not_ 9 (.paren (l 8) (bin 10 (null 11) .equal (x 12)))) (set 1 intT (x 20))) [20] = (.a intT, [some intT])
-- One layer goes at a time.
#guard prog [opt (opt intT), opt intT] (when_ 1 (isSome 10 (x 12)) (set 1 (opt intT) (x 20))) [20] = (.a (opt intT), [some (opt intT)])
-- Behind the `if` nothing of it is left.
#guard prog [opt intT, opt intT] (then_ (when_ 1 (isSome 10 (x 12))) (set 1 (opt intT) (x 20))) [20] = (.a (opt intT), [some (opt intT)])
-- It is an error of a type that has no `None`, and one of a `Variant` shows nothing.
#guard prog [intT, intT] (when_ 1 (isSome 10 (x 12))) = (.err [("no_operator", 10)], [])
#guard prog [.variant, intT] (when_ 1 (isSome 10 (x 12)) (run (x 20))) [20] = (.a intT, [some .variant])
-- x == None: x = "a", and then its type is the declared one again.
#guard prog [opt strT, strT] (when_ 1 (isSome 10 (x 12)) (then_ (set 1 strT (x 20)) (then_ (set 0 (opt strT) (str 21)) (run (x 22))))) [20, 22] =
  (.a strT, [some strT, some (opt strT)])

/-! ## `and`, `or`, `not` -/

-- if x != None and z: y = x
#guard prog [opt intT, intT, boolT] (when_ 1 (bin 9 (isSome 10 (x 12)) .and (z 13)) (set 1 intT (x 20))) [20] = (.a intT, [some intT])
-- if x == None or z: pass else: y = x
#guard prog [opt intT, intT, boolT] (when_ 1 (bin 9 (isNone 10 (x 12)) .or (z 13)) (no := set 1 intT (x 20))) [20] = (.a intT, [some intT])
-- if x != None or z: x is an int? still
#guard prog [opt intT, opt intT, boolT] (when_ 1 (bin 9 (isSome 10 (x 12)) .or (z 13)) (set 1 (opt intT) (x 20))) [20] = (.a (opt intT), [some (opt intT)])
-- In `a or b`, `b` is looked at where `a` does not hold.
#guard prog [opt boolT, boolT] (when_ 1 (bin 9 (isNone 10 (x 12)) .or (x 13))) [13] = (.a boolT, [some boolT])
#guard prog [boolT, boolT] (when_ 1 (bin 9 (int 10) .and (x 13))) = (.err [("mismatch", 10)], [])
-- As values.
#guard prog [boolT, boolT] (set 1 boolT (bin 9 (x 10) .and (not_ 11 (y 12)))) = (.a boolT, [])
#guard prog [opt intT, boolT] (set 1 boolT (bin 9 (isSome 10 (x 12)) .or (y 13))) = (.a boolT, [])
#guard prog [intT, boolT] (set 1 boolT (bin 9 (null 10) .equal (null 11))) = (.a boolT, [])

/-! ## `is` and `as` (§3.1.3) -/

-- if x is Base: y = x
#guard prog [node, base] (when_ 1 (is_ 10 (x 11) (ty 12 "Base")) (set 1 base (x 20))) [20] = (.a base, [some base])
#guard prog [node, base] (when_ 1 (is_ 10 (x 11) (ty 12 "Base") true) (no := set 1 base (x 20))) [20] = (.a base, [some base])
-- With a holding of its own.
#guard prog [object, main] (when_ 1 (is_ 10 (x 11) (ty 12 "Main")) (set 1 main (x 20))) [20] = (.a main, [some main])
-- All layers of `Option` go, and what is known of the inside stays.
#guard prog [opt (opt child), child] (when_ 1 (is_ 10 (x 11) (ty 12 "Base")) (set 1 child (x 20))) [20] = (.a child, [some child])
-- `x is Base or x is Child` is a Base, `x is Child or x is Main` an Object.
#guard prog [node, base] (when_ 1 (bin 9 (is_ 10 (x 11) (ty 12 "Base")) .or (is_ 13 (x 14) (ty 15 "Child"))) (set 1 base (x 20))) [14, 20] =
  (.a base, [some node, some base])
#guard prog [object, object] (when_ 1 (bin 9 (is_ 10 (x 11) (ty 12 "Child")) .or (is_ 13 (x 14) (ty 15 "Main"))) (set 1 object (x 20))) [20] =
  (.a object, [some object])
-- Two ways on which it is the same, each with a value of its own.
#guard prog [object, main, boolT] (when_ 1 (bin 9 (is_ 10 (x 11) (ty 12 "Main")) .or (is_ 13 (x 14) (ty 15 "Main"))) (set 1 main (x 20))) [20] =
  (.a main, [some main])
-- The object goes when the local is assigned, whatever has been shown of it.
#guard prog [object, object] (when_ 1 (is_ 10 (x 11) (ty 12 "Main")) (then_ (set 0 object (y 20)) (run (x 21)))) [21] = (.a object, [some object])
#guard prog [object, object, boolT]
  (when_ 1 (is_ 10 (x 11) (ty 12 "Main")) (then_ (when_ 2 (z 13) (set 0 object (y 20))) (set 1 object (x 21)))) [21] = (.a object, [some object])
/-- `Array[t]` -/
def arrType (n : Nat) (t : TypeExpr) : TypeExpr := .path (.mk (l n) (.mk (l n) (w "Array") [t]) [] none) 0
-- What the engine has as an array can be asked for. An enum of the program is a number there, which
-- the label cannot prove, so that gives `false` (§3.1.3 point 3). An `int?` it has not at all.
#guard prog [.variant, .variant] (when_ 1 (is_ 10 (x 11) (arrType 12 (ty 13 "Dir")))) = (.a .variant, [])
#guard prog [.variant, .variant] (when_ 1 (is_ 10 (x 11) (arrType 12 (ty 13 "int" 1)))) = (.err [("not_testable", 12)], [])
-- An error in what is tested, and nobody knows what was shown.
#guard prog [object, main] (when_ 1 (is_ 10 (x 11) (ty 12 "nowhere")) (set 1 main (x 20))) [20] = (.err [("undeclared", 12)], [none])
#guard prog [object, main] (when_ 1 (is_ 10 (nm 11 "nowhere") (ty 12 "Main")) (set 1 main (x 20))) [20] = (.err [("undeclared", 11)], [none])
#guard prog [node, node] (when_ 1 (is_ 10 (x 11) (ty 12 "Main"))) = (.err [("not_testable", 12)], [])
#guard prog [intT, intT] (when_ 1 (is_ 10 (x 11) (ty 12 "Main"))) = (.err [("not_testable", 12)], [])
#guard prog [opt node, node] (when_ 1 (is_ 10 (x 11) (ty 12 "Node" 1))) = (.err [("bad_target", 12)], [])
-- if is_instance_of(x, Main): y = x
def instanceOf (n : Nat) (e t : Expr) : Expr := .postfix (l n) (nm (n + 1) "is_instance_of") [call (n + 2) [arg e, arg t]]
#guard prog [object, main] (when_ 1 (instanceOf 10 (x 13) (nm 14 "Main")) (set 1 main (x 20))) [20] = (.a main, [some main])
#guard prog [node, node] (when_ 1 (instanceOf 10 (x 13) (nm 14 "Main"))) = (.err [("not_testable", 14)], [])
-- if is_instance_of(x, Array[int]): y = x
def arrayOf (n : Nat) (t : Expr) : Expr := .postfix (l n) (nm (n + 1) "Array") [.subscript (l (n + 2)) t]
#guard prog [.variant, .array intT] (when_ 1 (instanceOf 10 (x 13) (arrayOf 14 (nm 18 "int"))) (set 1 (.array intT) (x 20))) [20] =
  (.a (.array intT), [some (.array intT)])
#guard prog [.variant, boolT] (when_ 1 (instanceOf 10 (x 13) (arrayOf 14 (nm 18 "nowhere")))) = (.err [("undeclared", 18)], [])
-- if is_instance_of(x, 4): y = x. A number that stands for a kind shows nothing.
#guard prog [object, object] (when_ 1 (instanceOf 10 (x 13) (int 14)) (set 1 object (x 20))) [20] = (.a object, [some object])
#guard prog [object, main] (when_ 1 (instanceOf 10 (x 13) (int 14)) (set 1 main (x 20))) = (.err [("mismatch", 20)], [])
-- The two ways out, with `not`, `and` and `or`, and as a value.
#guard prog [object, intT, boolT] (when_ 1 (bin 9 (not_ 8 (instanceOf 10 (x 13) (y 14))) .and (z 15))) = (.a intT, [])
#guard prog [object, boolT, intT] (set 1 boolT (bin 9 (instanceOf 10 (x 13) (z 14)) .or (instanceOf 16 (x 19) (nm 20 "Main")))) = (.a boolT, [])
#guard prog [opt object, boolT, intT] (set 1 boolT (instanceOf 10 (x 13) (z 14))) = (.a boolT, [])
#guard prog [object, boolT] (set 1 boolT (instanceOf 10 (null 13) (int 14))) = (.a boolT, [])
-- if is_instance_of(20, z) or is_instance_of(x, z), with z: Script
#guard prog [node, boolT, .cls (.engine Front.Word.Script) []] (when_ 1 (bin 9 (instanceOf 10 (int 13) (z 14)) .or (instanceOf 15 (x 18) (z 19)))) =
  (.a boolT, [])
-- What is neither.
#guard prog [node, node] (when_ 1 (instanceOf 10 (x 13) (y 14))) = (.err [("overload", 12)], [])
#guard prog [node, node] (when_ 1 (instanceOf 10 (x 13) (nm 14 "nowhere"))) = (.err [("undeclared", 14)], [])
#guard prog [node, node] (when_ 1 (instanceOf 10 (nm 13 "nowhere") (int 14))) = (.err [("undeclared", 13)], [])
-- As values.
#guard prog [node, opt base] (set 1 (opt base) (as_ 10 (x 11) (ty 12 "Base"))) [10] = (.a (opt base), [some (opt base)])
#guard prog [base, node] (set 1 node (as_ 10 (x 11) (ty 12 "Node"))) [10] = (.a node, [some node])
#guard prog [opt (opt base), opt node] (set 1 (opt node) (as_ 10 (x 11) (ty 12 "Node"))) [10] = (.a (opt node), [some (opt node)])
#guard prog [.variant, opt main] (set 1 (opt main) (as_ 10 (x 11) (ty 12 "Main"))) [10] = (.a (opt main), [some (opt main)])
#guard prog [object, boolT] (set 1 boolT (is_ 10 (x 11) (ty 12 "Main"))) = (.a boolT, [])
#guard prog [object, boolT] (set 1 boolT (bin 9 (is_ 10 (nm 11 "twin") (ty 12 "Main")) .and (is_ 13 (x 14) (ty 15 "Main")))) = (.a boolT, [])

/-! ## In the arms of `a if c else b` -/

def pick (n : Nat) (a k b : Expr) : Expr := .ternary (l n) [(a, k)] b

-- y = x if x != None else 1
#guard prog [opt intT, intT] (set 1 intT (pick 9 (x 13) (isSome 10 (x 12)) (int 14))) [13] = (.a intT, [some intT])
-- y = 1 if x == None else x
#guard prog [opt intT, intT] (set 1 intT (pick 9 (int 14) (isNone 10 (x 12)) (x 13))) [13] = (.a intT, [some intT])
-- y = x if x != None and z else 1.5, where a `float` is wanted
#guard prog [opt intT, fltT, boolT] (set 1 fltT (pick 9 (x 13) (bin 8 (isSome 10 (x 12)) .and (z 15)) (flt 14))) = (.a fltT, [])
#guard prog [opt intT, fltT, boolT] (set 1 fltT (pick 9 (flt 14) (bin 8 (isNone 10 (x 12)) .or (z 15)) (x 13))) = (.a fltT, [])
-- y = x if x is Main or x is Main else y: each has a holding of its own.
#guard prog [object, main] (set 1 main (pick 9 (x 16) (bin 8 (is_ 10 (x 11) (ty 12 "Main")) .or (is_ 13 (x 14) (ty 15 "Main"))) (y 17))) [16] =
  (.a main, [some main])
#guard prog [object, main] (set 1 main (pick 9 (y 17) (is_ 10 (x 11) (ty 12 "Main") true) (x 16))) [16] = (.a main, [some main])
-- Of a constant one arm is left, and the other is checked too.
#guard prog [intT, intT] (set 1 intT (pick 9 (x 13) (bool 10) (y 14))) = (.a intT, [])
#guard prog [intT, intT] (set 1 intT (pick 9 (x 13) (bool 10) (str 14))) = (.err [("mismatch", 14)], [])
-- As a condition.
#guard prog [opt boolT, boolT] (when_ 1 (pick 9 (x 13) (isSome 10 (x 12)) (y 14))) [13] = (.a boolT, [some boolT])
-- a if c else b if d else e
#guard prog [opt intT, intT, opt intT] (set 1 intT (.ternary (l 9) [(x 13, isSome 10 (x 12)), (z 17, isSome 14 (z 16))] (int 18))) [13, 17] =
  (.a intT, [some intT, some intT])
-- (x as Main) in an arm lives to the end of the statement, and so does what the condition made.
#guard prog [object, opt main, boolT] (set 1 (opt main) (pick 9 (as_ 10 (x 11) (ty 12 "Main")) (z 13) (null 14))) = (.a (opt main), [])
#guard prog [object, boolT, boolT] (set 1 boolT (pick 9 (is_ 10 (as_ 11 (x 12) (ty 13 "Main")) (ty 14 "Main")) (z 15) (is_ 16 (as_ 17 (x 18) (ty 19 "Main")) (ty 20 "Main")))) =
  (.a boolT, [])
#guard prog [object, boolT, boolT]
  (set 1 boolT (pick 9 (y 21) (bin 8 (is_ 10 (as_ 11 (x 12) (ty 13 "Main")) (ty 14 "Main")) .or (is_ 16 (as_ 17 (x 18) (ty 19 "Main")) (ty 20 "Main"))) (z 15))) =
  (.a boolT, [])

/-! ## Many operands -/

/-- `z and z and ...` -/
def many (n : Nat) (op : SyntaxKinds.BinaryOp) : Expr := .binary (l 9) (z 10) ((List.range n).map fun i => (op, z (11 + i)))

def size (m : Cx → Step) : Nat :=
  let s := (m (cx none)).run view (params [strT, strT, boolT] names' [none, none, none] {})
  Ways.count (Emit.finish s.code.leads (s.code.fold (.values [])))

#guard (prog [strT, strT, boolT] (when_ 1 (many 200 .and) (set 1 strT (x 5)))).1 = .a strT
#guard (prog [strT, strT, boolT] (when_ 1 (many 200 .or) (set 1 strT (x 5)))).1 = .a strT
#guard size (when_ 1 (many 300 .and)) - size (when_ 1 (many 200 .and)) = size (when_ 1 (many 200 .and)) - size (when_ 1 (many 100 .and))
#guard size (when_ 1 (many 300 .or)) - size (when_ 1 (many 200 .or)) = size (when_ 1 (many 200 .or)) - size (when_ 1 (many 100 .or))

end Problems.Table.Tests
