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

end Problems.Table.Loops
