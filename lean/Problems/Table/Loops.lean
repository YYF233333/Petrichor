import Problems.Table.Places

/-
Examples for loops (docs/spec 03 §3.7.2, §3.7.3, 04 §4.3.1, §4.5.2) in the project of
Problems/Table/Calls.lean.
-/

namespace Problems.Table.Loops
open Check Out Types Syntax Problems.Table.Walk Problems.Table.Calls Problems.Table.Tests Problems.Table.Flow Problems.Table.Places

/-- Its body has the node `n + 1`. -/
def while_ (n : Nat) (e : Expr) (ss : List Stmt) : Stmt := .while_ (l n) e (block (n + 1) ss)
def break_ (n : Nat) : Stmt := .break_ (l n)
def continue_ (n : Nat) : Stmt := .continue_ (l n)

/-! ## `while` -/

#guard is [boolT] .void [while_ 1 (x 3) []]
-- while x < 3: x += 1
def less (n : Nat) (a b : Expr) : Expr := bin n a .less b
#guard is [intT] intT [while_ 1 (less 3 (x 4) (int 5)) [put 6 (x 7) (int 8) .plusEqual], ret 9 (x 10)]
#guard errs [intT] .void [while_ 1 (x 3) []] [("mismatch", 3)]
#guard errs [] .void [break_ 1] [("outside_loop", 1)]
#guard errs [] .void [continue_ 1] [("outside_loop", 1)]
-- while true: pass. Nothing comes behind it, so nothing has to be returned.
#guard is [] intT [while_ 1 (bool 3) []]
#guard errs [boolT] intT [while_ 1 (bool 3) [if_ 10 (x 13) [break_ 14]]] [("no_return", 0)]
#guard is [boolT] intT [while_ 1 (bool 3) [if_ 10 (x 13) [ret 14 (int 15)]]]

/-! ## A value on every way -/

-- var a: Base
-- while z: a = x
#guard errs [base, base, boolT] base [varT 1 "a" (ty 2 "Base"), while_ 10 (z 13) [set_ 14 "a" (x 16)], ret 3 (a 4)] [("unassigned", 4)]
-- while true: a = x; break
#guard is [base, base, boolT] base [varT 1 "a" (ty 2 "Base"), while_ 10 (bool 13) [set_ 14 "a" (x 16), break_ 17], ret 3 (a 4)]
#guard is [main, main, boolT] main [varT 1 "a" (ty 2 "Main"), while_ 10 (bool 13) [set_ 14 "a" (x 16), break_ 17], ret 3 (a 4)]
#guard errs [main, main, boolT] main [varT 1 "a" (ty 2 "Main"), while_ 10 (bool 13) [if_ 20 (z 23) [break_ 24], set_ 14 "a" (x 16)], ret 3 (a 4)]
  [("unassigned", 4)]
-- Of the first round nothing is known in the second: the use of `a` stands before its assignment.
#guard errs [base, base, boolT] .void [varT 1 "a" (ty 2 "Base"), while_ 10 (z 13) [do_ (a 5), set_ 14 "a" (x 16)]] [("unassigned", 5)]

/-! ## What is shown at the head (§3.7.2) -/

-- if x == None: return; while z: x; x = y. In the second round `x` is an `int?`.
def early (n : Nat) (e : Expr) : Stmt := if_ n e [ret (n + 5)]
#guard func [opt intT, opt intT, boolT] .void
  [early 1 (isNone 20 (x 22)), while_ 10 (z 13) [do_ (x 30), set_ 14 "x" (y 16)], do_ (x 31)] [30, 31]
  = (.a .void, [some (opt intT), some (opt intT)])
-- Nothing assigns it, so it stays an `int`.
#guard func [opt intT, opt intT, boolT] .void
  [early 1 (isNone 20 (x 22)), while_ 10 (z 13) [do_ (x 30)], do_ (x 31)] [30, 31] = (.a .void, [some intT, some intT])
-- It is shown again before the next round.
#guard func [opt intT, opt intT, boolT] .void
  [early 1 (isNone 20 (x 22)), while_ 10 (z 13) [do_ (x 30), set_ 14 "x" (y 16), early 40 (isNone 50 (x 52))], do_ (x 31)] [30, 31]
  = (.a .void, [some intT, some intT])
-- The same with an object, which the code holds beside `x`.
#guard func [opt main, opt main, boolT] .void
  [early 1 (isNone 20 (x 22)), while_ 10 (z 13) [do_ (x 30), set_ 14 "x" (y 16)], do_ (x 31)] [30, 31]
  = (.a .void, [some (opt main), some (opt main)])
#guard func [opt main, opt main, boolT] .void
  [early 1 (isNone 20 (x 22)), while_ 10 (z 13) [do_ (x 30), set_ 14 "x" (y 16), early 40 (isNone 50 (x 52))], do_ (x 31)] [30, 31]
  = (.a .void, [some main, some main])
-- A part of it is written, and it is known all the same.
#guard func [opt crate, main, boolT] .void
  [early 1 (isNone 20 (x 22)), while_ 30 (z 33) [put 40 (on 41 (x 42) [dot 43 "count"]) (int 44) .plusEqual], do_ (x 50)] [50] = (.a .void, [some crate])
-- while x == None: x = y. Behind it `x` is known.
#guard func [opt main, opt main] .void [while_ 10 (isNone 20 (x 22)) [set_ 14 "x" (y 16)], do_ (x 31)] [31] = (.a .void, [some main])
#guard func [Tests.object, Tests.object, boolT] .void
  [early 1 (is_ 20 (x 21) (ty 22 "Main") true), while_ 10 (z 13) [do_ (x 30), set_ 14 "x" (y 16)], do_ (x 31)] [30, 31]
  = (.a .void, [some Tests.object, some Tests.object])

/-! ## Loops in loops -/

-- The inner one takes away what both know at the head of the outer one.
#guard func [opt main, opt main, boolT] .void
  [early 1 (isNone 20 (x 22)),
    while_ 10 (z 13) [do_ (x 30), while_ 60 (z 63) [do_ (x 32), if_ 70 (z 73) [set_ 14 "x" (y 16), continue_ 74], if_ 80 (z 83) [break_ 84]]], do_ (x 31)]
  [30, 32, 31] = (.a .void, [some (opt main), some (opt main), some (opt main)])
#guard is [intT, intT, boolT] intT
  [while_ 10 (z 13) [put 1 (x 2) (int 3) .plusEqual, while_ 60 (z 63) [put 4 (y 5) (x 6) .plusEqual, if_ 70 (z 73) [ret 7 (y 8)]]], ret 9 (x 90)]

/-- So many loops in each other, and each takes away what was known of `x` before it. -/
def deep : Nat → Nat → List Stmt
  | 0, n => [do_ (x (n + 1))]
  | d + 1, n => [set_ (n + 1) "x" (y (n + 3)), early (n + 4) (isNone (n + 12) (x (n + 14))),
      while_ (n + 20) (z (n + 22)) ([do_ (x (n + 23))] ++ deep d (n + 40) ++ [set_ (n + 24) "x" (y (n + 26))])]
#guard is [opt intT, opt intT, boolT] .void (deep 5 100)
-- From the ninth on, the body runs once: the rounds would double with each loop.
#guard errs [opt intT, opt intT, boolT] .void (deep 9 100) [("loop_types", 440)]

/-! ## When objects go (§4.3.1) -/

-- while x: var a = Main.new(1)
#guard order (lives [boolT] .void [while_ 10 (x 13) [var_ 1 "a" (new 2)], do_ (Lives.greet 20)] ["true", "true", "false"])
  ["a call", "r1 goes", "a call", "r2 goes", "a call", "r3 goes", "it returns"]
-- var b = Main.new(1); while x: b = Main.new(1); greet("a")
#guard order (lives [boolT] .void [var_ 30 "b" (new 31), while_ 10 (x 13) [set_ 1 "b" (new 3), do_ (Lives.greet 20)]] ["true", "true", "false"])
  ["a call", "a call", "r1 goes", "a call", "r3 goes", "a call", "r2 goes", "a call", "r5 goes", "r4 goes", "it returns"]
-- break leaves with what the body holds.
#guard order (lives [boolT] .void [while_ 10 (bool 13) [var_ 1 "a" (new 2), break_ 7], do_ (Lives.greet 20)] [])
  ["a call", "r1 goes", "a call", "r2 goes", "it returns"]

/-! ## `for` (§3.7.3) -/

/-- `for v: t in e`. Its body has the node `n + 1`. -/
def for_ (n : Nat) (e : Expr) (ss : List Stmt) (t : Option TypeExpr := none) (x : String := "v") : Stmt := .for_ (l n) (Calls.id x) t e (block (n + 1) ss)
def v (n : Nat) : Expr := nm n "v"
def range (n : Nat) (es : List Expr) : Expr := on n (nm (n + 1) "range") [call (n + 2) (es.map arg)]
def arr (n : Nat) (es : List Expr) : Expr := .array (l n) es

/-- The type of `v` in `for v in x`. -/
def item (t : View) (type : Option TypeExpr := none) : Is × List (Option View) := func [t] .void [for_ 1 (x 3) [do_ (v 4)] type] [4]
#guard item intT = (.a .void, [some intT])
#guard item strT = (.a .void, [some strT])
#guard item (.array main) = (.a .void, [some main])
#guard item (.dict strT intT) = (.a .void, [some strT])
#guard item (.builtin .bareArray) = (.a .void, [some .variant])
#guard item (.builtin .bareDict) = (.a .void, [some .variant])
#guard item (.builtin .packedInt32Array) = (.a .void, [some intT])
#guard item (.builtin .packedStringArray) = (.a .void, [some strT])
-- An object says itself where to begin and whether to go on.
#guard item three = (.a .void, [some intT])
#guard item three (some (ty 6 "float")) = (.a .void, [some fltT])
#guard (item main).1 = .err [("not_iterable", 3)]
#guard (item node).1 = .err [("not_iterable", 3)]
#guard (item fltT).1 = .err [("not_iterable", 3)]
#guard (item (opt intT)).1 = .err [("not_iterable", 3)]
#guard (item .variant).1 = .err [("not_iterable", 3)]
#guard func [] .void [for_ 1 (range 10 [int 13, int 14]) [do_ (v 4)]] [4] = (.a .void, [some intT])
#guard func [] .void [for_ 1 (range 10 [int 13, int 14, int 15]) [do_ (v 4)]] [4] = (.a .void, [some intT])
#guard func [] .void [for_ 1 (arr 10 [int 13, int 14]) [do_ (v 4)]] [4] = (.a .void, [some intT])
#guard errs [strT] .void [for_ 1 (range 10 [x 13]) []] [("mismatch", 13)]
#guard errs [] .void [for_ 1 (range 10 [int 1, int 14, .literal (l 15) (.int 0)]) []] [("const_fails", 15)]
-- With a type: a conversion, a test that has to hold, or neither.
#guard item intT (some (ty 6 "float")) = (.a .void, [some fltT])
#guard item (.array Tests.object) (some (ty 6 "Main")) = (.a .void, [some main])
#guard item (.array (opt main)) (some (ty 6 "Main")) = (.a .void, [some main])
#guard item (.builtin .bareArray) (some (ty 6 "int")) = (.a .void, [some intT])
#guard item (.builtin .bareArray) (some (ty 6 "Main")) = (.a .void, [some main])
#guard (item strT (some (ty 6 "int"))).1 = .err [("mismatch", 6)]
#guard func [] .void [for_ 1 (arr 10 [int 13, int 14]) [do_ (v 4)] (some (ty 6 "float"))] [4] = (.a .void, [some fltT])

-- Each item of a literal goes for the type by itself: as it is, by a conversion, or by a test in its round.
#guard func [node, base] .void [for_ 1 (arr 10 [x 13, y 14]) [do_ (v 4)] (some (ty 6 "Base"))] [4] = (.a .void, [some base])
#guard func [opt main, main] .void [for_ 1 (arr 10 [x 13, y 14]) [do_ (v 4)] (some (ty 6 "Main"))] [4] = (.a .void, [some main])
#guard func [.variant] .void [for_ 1 (arr 10 [x 13, int 14]) [do_ (v 4)] (some (ty 6 "float"))] [4] = (.a .void, [some fltT])
#guard errs [node, strT] .void [for_ 1 (arr 10 [x 13, y 14]) [] (some (ty 6 "Base"))] [("mismatch", 14)]

-- It is tested behind the head, once in the code and not once for each. What fits has no test.
def testedIn (ts : List View) (es : List Expr) : Nat × Nat :=
  let text := ((written ts .void (body .void [for_ 1 (.array (l 10) es) [do_ (v 4)] (some (ty 6 "Main"))])).1.print.splitOn "contract f").getD 1 ""
  match text.splitOn "join {" with
  | first :: rest => ((first.splitOn "object.as").length - 1, ((" ".intercalate rest).splitOn "object.as").length - 1)
  | [] => (0, 0)
#guard testedIn [node, node] [x 13, y 14] = (0, 1)
#guard testedIn [main, node] [x 13, y 14] = (0, 1)
#guard testedIn [node, opt node] [x 13, y 14] = (0, 2)
#guard testedIn [main, main] [x 13, y 14] = (0, 0)

/-! ## Errors in a round -/

-- The round that counts comes after others, whose errors are dropped. So it has to find each of them itself,
-- though the error leaves `x` or `y` with a value of which nothing is known.
#guard errs [main, opt main] .void [for_ 10 (int 13) [set_ 14 "x" (y 16)]] [("mismatch", 16)]
#guard errs [opt main] .void [while_ 10 (isSome 13 (x 15)) [set_ 16 "x" (on 18 (x 19) [dot 20 "nowhere"])]] [("no_member", 20)]
#guard errs [opt main, opt main] .void [while_ 10 (isSome 13 (x 15)) [set_ 16 "y" (on 18 (x 19) [dot 20 "nowhere"]), set_ 26 "x" (y 28)]] [("no_member", 20)]

/-! ## Names of a loop (§2.3.2) -/

#guard errs [intT] .void [for_ 1 (x 3) [var_ 5 "v" (int 6)]] [("duplicate", 5)]
#guard is [intT] .void [for_ 1 (x 3) [if_ 20 (bool 23) [var_ 5 "v" (int 6)]]]
#guard errs [intT] .void [for_ 1 (x 3) [], do_ (v 4)] [("undeclared", 4)]
-- It can be assigned, and that moves nothing on (§3.5.5 point 1).
#guard is [intT] .void [for_ 1 (x 3) [put 5 (v 6) (int 7) .plusEqual]]
#guard is [.array main, main] .void [for_ 1 (x 3) [set_ 5 "v" (y 7)]]
#guard is [intT, boolT] .void [for_ 1 (x 3) [if_ 20 (y 23) [continue_ 24], for_ 30 (v 33) [if_ 40 (y 43) [break_ 44]] (x := "z")]]

/-! ## Whether a round runs (§3.7.3 point 3) -/

/-- var a: Main; for v in e: a = x; return a -/
def after (e : Expr) : Is := (func [main, intT] main [varT 1 "a" (ty 2 "Main"), for_ 10 e [set_ 14 "a" (x 16)], ret 3 (a 4)]).1
#guard after (int 13) = .a main
#guard after (range 20 [int 23]) = .a main
#guard after (arr 20 [int 23]) = .a main
#guard after (str 13) = .a main
#guard after (y 13) = .err [("unassigned", 4)]
#guard after (range 20 [y 23]) = .err [("unassigned", 4)]
#guard after (range 20 [int 23, .literal (l 24) (.int 0)]) = .err [("unassigned", 4)]
#guard after (arr 20 []) ≠ .a main
-- A `break` before the assignment is a way around it.
#guard (func [main, boolT] main [varT 1 "a" (ty 2 "Main"), for_ 10 (int 13) [if_ 20 (y 23) [break_ 24], set_ 14 "a" (x 16)], ret 3 (a 4)]).1
  = .err [("unassigned", 4)]
#guard is [main, boolT] main [varT 1 "a" (ty 2 "Main"), for_ 10 (int 13) [set_ 14 "a" (x 16), if_ 20 (y 23) [break_ 24], if_ 30 (y 33) [continue_ 34]], ret 3 (a 4)]

/-! ## The code (§4.5.2) -/

-- The source is held once, and each item once a round.
#guard copies' [.array main] [for_ 1 (x 3) []] "Array[Script2_0]" = 1
#guard copies' [.array main] [for_ 1 (x 3) []] "Script2_0" = 1

/-! ## When objects go (§4.3.1) -/

-- for v in x: greet("a"), where `x` is an object. r1 is the first state, r2 and r7 are the arrays that
-- `_iter_init` and `_iter_next` get. The old state goes when the new one is there, and the array with the
-- question, so before the round.
#guard order (lives [three] .void [for_ 10 (x 13) [do_ (Lives.greet 20)]] ["true", "true", "true", "false"])
  ["variant.of", "array.new", "array.push", "a call", "r1 goes", "r3 goes", "r2 goes", "r4 goes", "a call", "a call", "r6 goes",
    "array.new", "array.push", "a call", "r8 goes", "r7 goes", "r9 goes", "r5 goes", "a slot goes", "it returns", "x goes"]
-- for v in x: var a = Main.new(1); greet("a"). The locals of a round go before its item, both before the next one.
#guard order (lives [.array main] .void [for_ 10 (x 13) [var_ 1 "a" (new 2), do_ (Lives.greet 20)], do_ (Lives.greet 30)] ["true", "true", "false"])
  ["a call", "a call", "r2 goes", "r1 goes", "a slot goes", "a call", "a call", "r4 goes", "r3 goes", "a slot goes", "a call", "r5 goes", "it returns", "x goes"]

end Problems.Table.Loops
