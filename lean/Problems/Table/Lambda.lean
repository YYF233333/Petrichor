import Problems.Table.Function
import CoreE.Text
import Problems.Table.Ways

/-
Examples for lambdas (docs/spec 03 §3.3 point 5, §3.2.2), as statements of `User.f` in the project
of Problems/Table/Function.lean, with the parameters

    x: int, y: int?, o: Object, who: Enemy?, loot2: Loot, xs: Array[int], sure: bool

`is t ss` says that the statements of a function that gives a `t` are right, and that their code
keeps the rules of `Check.Fit`, the entries of the lambdas too; `errs t ss es` which errors they
have, at which nodes; and `takes ss i` what the entry of the `i`-th lambda takes behind its context.
-/

namespace Problems.Table.Lambda
open Check Out Types Syntax
open Problems.Table.Walk (Is l int flt str bool intT strT)
open Problems.Table.Engine hiding view go
open Problems.Table.Function

local infixr:60 " ≫ " => Step.seq

def inputs : List (String × View) :=
  [("x", intT), ("y", .option intT), ("o", eng "Object"), ("who", .option enemy), ("loot2", script 8), ("xs", .array intT), ("sure", .builtin .bool)]

/-- The node of the function. -/
def fn : UInt32 := 900

def params (vs : List (Option Any)) (s : St) : St :=
  (inputs.zip vs).foldl (init := s) fun s ((n, t), v) =>
    s.declare { decl := { name := w n, kind := .param, node := fn, block := fn }, type := .ok t, constant := .error (.syntax 0), alias := .ok none }
      { empty := .ok false, held := .ok {} } v

/-- `C` is the class whose method has the statements, and `d` that method. -/
def body (t : View) (ss : List Stmt) (c : Cx) : Step :=
  let c := { c with inside := { fn, gives := some (pure t), block := fn } }
  .scope (Check.Walk.stmts c ss) ≫ c.ends ⟨.decl ⟨7, 4⟩, .node 0⟩

def context (ss : List Stmt) (d : DeclId := ⟨7, 4⟩) (C : View := script 7) : Cx :=
  { Engine.context view d C none with
    entry := Rows.key `func d, lambdas := fun _ => Mention.lambdas (Mention.stmts ss []) }

def program (t : View) (ss : List Stmt) (d : DeclId := ⟨7, 4⟩) (C : View := script 7) : CoreE.EProgram × Option String :=
  let code : Vals (Rows.receiver names C.ty :: inputs.map (·.2.ty)) → W (Val t.ty)
    | .cons self vs => fun w =>
      let (kept, w) := names.id C.ty w
      let s := (body t ss { context ss d C with self := some ⟨_, self⟩, kept }).run view (params (Ways.anys vs) { code := w })
      (nothing t.ty, if t = .void then s.code.stop (.code (.ret [])) else s.code)
  Sample.written code names (pure [])

def run (t : View) (ss : List Stmt) (d : DeclId := ⟨7, 4⟩) (C : View := script 7) : Is :=
  let s := (body t ss (context ss d C)).run view (params (inputs.map fun _ => none) {})
  let missing := s.reports.filterMap fun d => match d.issue with | .internal m => (m.splitOn ": not written yet").head? | _ => none
  if !missing.isEmpty then .unwritten missing.reverse
  else if !s.reports.isEmpty then
    .err <| (s.reports.map fun d => (d.issue.code, match d.at_ with | .code ⟨_, .node n⟩ | .code ⟨_, .name n⟩ => n | _ => 999)).mergeSort (·.2 ≤ ·.2)
  else match (program t ss d C).2 with
    | none => .a t
    | some why => .unfit why

def is (t : View) (ss : List Stmt) : Bool := run t ss = .a t
def errs (t : View) (ss : List Stmt) (es : List (String × UInt32)) : Bool := run t ss = .err es
def takes (ss : List Stmt) (i : Nat := 0) (d : DeclId := ⟨7, 4⟩) (C : View := script 7) : List String :=
  match (program .void ss d C).1.entries[i + 1]? with
  | some e => (e.params.drop 1).map fun (x, _) => ((e.vars.getD x.toNat "").splitOn "_").headD ""
  | none => ["no such entry"]

/-! ## Writing them -/

def block (n : Nat) (ss : List Stmt) : Block := .present (l n) ss
def ty (n : Nat) (s : String) (options : UInt8 := 0) : TypeExpr := .path (.mk (l n) (.mk (l n) (w s) []) [] none) options
def id_ (s : String) : Option Ident := some { name := w s, token := 0 }
def var_ (n : Nat) (x : String) (e : Expr) : Stmt := .var (l n) (id_ x) none false (some e)
def ret (n : Nat) (e : Option Expr := none) : Stmt := .return_ (l n) e
def set_ (n : Nat) (x : String) (e : Expr) : Stmt := .assign (l n) .equal (nm (n + 1) x) e
def do_ (e : Expr) : Stmt := .expr (l 0) e
def par (n : Nat) (x : String) (t : Option TypeExpr := none) : Param := .mk (l n) false (id_ x) t false false none
/-- The lambda `n`, whose body is the node `n + 1`. -/
def fun_ (n : Nat) (ps : List Param) (ss : List Stmt) (r : Option TypeExpr := none) : Expr :=
  .lambda (l n) false none (.present (l 0) ps) r (block (n + 1) ss)
def add (n : Nat) (a b : Expr) : Expr := .binary (l n) a [(.add, b)]
/-- `e.call(as)` -/
def calls (n : Nat) (e : Expr) (as : List Expr) : Expr := .postfix (l n) e [dot (n + 1) "call", call (n + 2) as]

def showIs : Is → String | .a _ => "a" | .err e => s!"{e}" | .unwritten p => s!"{p}" | .unfit w => w

def notNone (n : Nat) (e : Expr) : Expr := .binary (l n) e [(.notEqual, .literal (l (n + 1)) .none)]
def if_ (n : Nat) (e : Expr) (yes : List Stmt) (no : Option (List Stmt) := none) : Stmt :=
  .if_ (l n) [.mk (l 0) e (block (n + 1) yes)] (no.map fun ss => .mk (l 0) (block (n + 2) ss))
def pick (n : Nat) (a k b : Expr) : Expr := .ternary (l n) [(a, k)] b
def m_ (n : Nat) (e : Expr) (x : String) (as : List Expr) : Expr := .postfix (l n) e [dot (n + 1) x, call (n + 2) as]
def filter_ (f : Expr) : Expr := m_ 40 (nm 43 "xs") "filter" [f]
/-- `var act = f`, and more behind it. -/
def act_ (f : Expr) (more : List Stmt := []) : List Stmt := var_ 1 "act" f :: more
def void_ (ss : List Stmt) : Expr := fun_ 10 [] ss
/-- `func() -> int: return e` -/
def int_ (e : Expr) : Expr := fun_ 10 [] [ret 14 (some e)] (some (ty 18 "int"))

/-! ## What it captures (§3.3 point 5) -/

-- var act = func(n: int) -> int: return x + n
-- return act.call(1)
#guard is intT [var_ 1 "act" (fun_ 10 [par 12 "n" (ty 13 "int")] [ret 14 (some (add 15 (nm 16 "x") (nm 17 "n")))] (some (ty 18 "int"))),
  ret 2 (some (calls 3 (nm 6 "act") [int 7]))]
#guard takes (act_ (void_ [])) = []
-- Each once, with a holding and without.
#guard is .void (act_ (void_ [do_ (nm 14 "o"), do_ (nm 15 "sure"), do_ (nm 16 "o")]))
#guard takes (act_ (void_ [do_ (nm 14 "o"), do_ (nm 15 "sure"), do_ (nm 16 "o")])) = ["o", "sure"]
-- In the order of the source, and not in that in which the code runs: o if sure else o
#guard takes (act_ (void_ [do_ (pick 14 (nm 15 "o") (nm 16 "sure") (nm 17 "o")), do_ (nm 18 "loot2")])) = ["o", "sure", "loot2"]
-- What is behind a `return` too.
#guard is .void (act_ (void_ [ret 14, do_ (nm 15 "o")]))
#guard takes (act_ (void_ [ret 14, do_ (nm 15 "o")])) = ["o"]
-- `self`, for a member and by its name. The new `act` is not there yet, so it is the member.
#guard is .void (act_ (void_ [do_ (nm 13 "x"), do_ (nm 14 "act"), do_ (.self (l 15))]))
#guard takes (act_ (void_ [do_ (nm 13 "x"), do_ (nm 14 "act"), do_ (.self (l 15))])) = ["x", "self"]
#guard is .void (act_ (void_ [do_ (.postfix (l 14) (nm 15 "hero") [dot 16 "plain", call 17 []])]))
-- In a class whose objects are counted, it has a reference of its own: `plain` and `pressed` in Loot.
def inLoot : List Stmt := act_ (void_ [do_ (.postfix (l 14) (nm 15 "plain") [call 17 []]), do_ (nm 18 "pressed"), do_ (.self (l 19))])
#guard run .void inLoot ⟨8, 2⟩ (script 8) = .a .void
#guard takes inLoot 0 ⟨8, 2⟩ (script 8) = ["self"]
#guard ((CoreE.EProgram.print (program .void inLoot ⟨8, 2⟩ (script 8)).1).splitOn "op[ask object.hold").length = 2
-- if y != None: var act = func() -> int: return y + 1
#guard is .void [if_ 50 (notNone 53 (nm 55 "y")) [var_ 1 "act" (int_ (add 15 (nm 16 "y") (int 17)))]]
#guard errs .void (act_ (int_ (add 15 (nm 16 "y") (int 17)))) [("no_operator", 999)]
-- One in another: what the inner one captures, the outer one does too.
def nested : List Stmt := act_ (void_ [var_ 20 "n" (fun_ 21 [] [do_ (nm 24 "o"), do_ (nm 25 "x")]), do_ (nm 26 "loot2")])
#guard is .void nested
#guard [0, 1].map (fun i => takes nested i) = [["o", "x"], ["o", "x", "loot2"]]
-- Its own locals are none of that, even of the same name.
#guard is .void (act_ (void_ [var_ 14 "x" (int 16), set_ 17 "x" (int 19)]))
#guard takes (act_ (void_ [var_ 14 "x" (int 16), do_ (nm 17 "x")])) = []
#guard errs .void (act_ (void_ [set_ 14 "x" (int 16)])) [("not_writable", 15)]
-- var a: Enemy; var act = func(): a
#guard errs .void [.var (l 1) (id_ "a") (some (ty 2 "Enemy")) false none, var_ 3 "act" (void_ [do_ (nm 14 "a")])] [("unassigned", 14)]
-- Behind it, `x` can be assigned as before, and is an int still.
#guard is intT (act_ (void_ [do_ (nm 14 "x")]) [set_ 20 "x" (int 22), ret 23 (some (nm 24 "x"))])

/-! ## Its signature (§3.2.2) -/

-- return xs.filter(func(n): return n > x)
#guard is (.array intT) [ret 1 (some (filter_ (fun_ 10 [par 12 "n"] [ret 14 (some (.binary (l 15) (nm 16 "n") [(.greater, nm 17 "x")]))])))]
#guard errs (.array intT) [ret 1 (some (filter_ (fun_ 10 [par 12 "n"] [ret 14 (some (nm 16 "n"))])))] [("mismatch", 16)]
-- hero.pressed.connect(func(): loot2), hero.hurt.connect(func(by): by)
#guard is .void [do_ (with_ "pressed" "connect" [fun_ 20 [] [do_ (nm 25 "loot2")]])]
#guard is .void [do_ (with_ "hurt" "connect" [fun_ 20 [par 22 "by"] [do_ (nm 25 "by")]])]
#guard errs .void [do_ (with_ "hurt" "connect" [fun_ 20 [] []])] [("mismatch", 20)]
#guard errs .void (act_ (fun_ 10 [par 12 "n"] [])) [("needs_type", 12)]
#guard errs .void (act_ (fun_ 10 [par 12 "n" (ty 13 "int"), par 14 "n" (ty 15 "int")] [])) [("duplicate", 14)]
#guard errs .void (act_ (fun_ 10 [] [ret 14 (some (int 15))] (some (ty 18 "String")))) [("mismatch", 15)]
#guard errs .void (act_ (fun_ 10 [] [if_ 14 (nm 17 "sure") [ret 18 (some (int 19))]] (some (ty 20 "int")))) [("no_return", 10)]

/-! ## What it gives, by its `return`s -/

/-- `return func(...): ss`, and its type. -/
def gives (ps : List Param) (ss : List Stmt) : Option View :=
  let s := (body .void (act_ (fun_ 10 ps ss)) (context (act_ (fun_ 10 ps ss)))).run view (params (inputs.map fun _ => none) {})
  match (s.slot 10).got with | .val (.func _ _ _ _ r) => some r | _ => none

#guard is .void (act_ (fun_ 10 [] [ret 14 (some (int 15))]))
#guard gives [] [ret 14 (some (int 15))] = some intT
#guard gives [] [do_ (int 15)] = some .void
-- if sure: return x else: return 1.5
#guard is .void (act_ (fun_ 10 [] [if_ 14 (nm 17 "sure") [ret 18 (some (nm 19 "x"))] (some [ret 20 (some (flt 21))])]))
#guard gives [] [if_ 14 (nm 17 "sure") [ret 18 (some (nm 19 "x"))] (some [ret 20 (some (flt 21))])] = some (.builtin .float)
-- if sure: return None else: return x
#guard is .void (act_ (fun_ 10 [] [if_ 14 (nm 17 "sure") [ret 18 (some (.literal (l 19) .none))] (some [ret 20 (some (nm 21 "x"))])]))
#guard gives [] [if_ 14 (nm 17 "sure") [ret 18 (some (.literal (l 19) .none))] (some [ret 20 (some (nm 21 "x"))])] = some (.option intT)
-- One that is not reached does not count, and has to fit.
#guard gives [] [ret 14 (some (nm 15 "x")), ret 16 (some (bool 17))] = some intT
#guard errs .void (act_ (fun_ 10 [] [ret 14 (some (nm 15 "x")), ret 16 (some (bool 17))])) [("mismatch", 17)]
#guard errs .void (act_ (fun_ 10 [] [if_ 14 (nm 17 "sure") [ret 18 (some (nm 19 "x"))] (some [ret 20 (some (str 21))])])) [("no_common_type", 10)]
#guard errs .void (act_ (fun_ 10 [] [ret 14 (some (.array (l 15) []))])) [("untyped", 10)]
#guard errs .void (act_ (fun_ 10 [] [if_ 14 (nm 17 "sure") [ret 18 (some (nm 19 "x"))] (some [ret 20])])) [("returns_nothing", 20)]
#guard errs .void (act_ (fun_ 10 [] [if_ 14 (nm 17 "sure") [ret 18 (some (nm 19 "x"))]])) [("no_return", 10)]
-- An error in it is said once.
#guard errs .void (act_ (fun_ 10 [] [do_ (nm 14 "nowhere"), ret 15 (some (nm 16 "x"))])) [("undeclared", 14)]
#guard errs .void (act_ (fun_ 10 [] [ret 15 (some (nm 16 "nowhere"))])) [("undeclared", 16)]
-- return xs.map(func(n): return [n])
#guard is (.array (.array intT)) [ret 1 (some (m_ 40 (nm 43 "xs") "map" [fun_ 10 [par 12 "n"] [ret 14 (some (.array (l 15) [nm 16 "n"]))]]))]
-- var act = func(): return func(): return loot2
#guard is .void (act_ (fun_ 10 [] [ret 14 (some (fun_ 20 [] [ret 24 (some (nm 25 "loot2"))]))]))
#guard gives [] [ret 14 (some (fun_ 20 [] [ret 24 (some (nm 25 "loot2"))]))] = some (func [] (script 8))
#guard [0, 1].map (fun i => takes (act_ (fun_ 10 [] [ret 14 (some (fun_ 20 [] [ret 24 (some (nm 25 "loot2"))]))])) i) = [["loot2"], ["loot2"]]

/-! ## How often a body is gone through -/

/-- `func(): return func(): return ... act`, so many times. -/
def deep : Nat → Expr
  | 0 => nm 14 "act"
  | k + 1 => fun_ (100 + 10 * k) [] [ret (102 + 10 * k) (some (deep k))]

/-- How many facts are asked for it. Whoever comes to the innermost `act` looks for its member. -/
unsafe def asked (e : Expr) : IO Nat := do
  let n ← IO.mkRef 0
  let v : Front.DeclView := { Function.view with fact := fun f => unsafeBaseIO (do n.modify (· + 1); return Function.view.fact f) }
  let s := (body .void (act_ e) (context (act_ e))).run v (params (inputs.map fun _ => none) {})
  if s.reports.isEmpty then n.get else throw (.userError "an error")

-- One fact more for each lambda. With two rounds in each it would be twice as many.
#eval show IO Unit from unsafe do
  let (few, many) := (← asked (deep 4), ← asked (deep 16))
  unless many ≤ 2 * few do throw (.userError s!"{few} facts for 4 lambdas in each other, and {many} for 16")

end Problems.Table.Lambda
