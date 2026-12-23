import Problems.Table.Flow
import CoreE.Text

/-
Examples for what is assigned to (docs/spec 03 §3.5.5, 04 §4.3.2) in the project of
Problems/Table/Calls.lean: the errors, code that `Check.Fit` accepts, and the order in which it runs.
-/

namespace Problems.Table.Places
open Check Out Types Syntax Problems.Table.Walk Problems.Table.Calls Problems.Table.Tests Problems.Table.Flow

/-- `target = e`, `target op= e` -/
def put (n : Nat) (target e : Expr) (op : SyntaxKinds.AssignOp := .equal) : Stmt := .assign (l n) op target e
def at_ (n : Nat) (e : Expr) : Link := .subscript (l n) e
/-- `self.x` -/
def own (n : Nat) (x : String) (ls : List Link := []) : Expr := .postfix (l n) (.self (l (n + 1))) (dot (n + 2) x :: ls)
def on (n : Nat) (e : Expr) (ls : List Link) : Expr := .postfix (l n) e ls
def vec : View := .builtin .vector2
def zero (n : Nat) : Expr := .literal (l n) (.float 0)
/-- `Pos(x = 0.0, y = 0.0)` -/
def aPos (n : Nat) : Expr :=
  on n (nm (n + 1) "Pos") [call (n + 2) [named (n + 3) "x" (zero (n + 4)), named (n + 5) "y" (zero (n + 6))]]

/-! ## Members -/

-- name = "a"; self.name = "a"; other.hp = 1; total = 1 through its class; ages["a"] = 1
#guard is [] .void [put 1 (nm 2 "name") (str 3)]
#guard is [] .void [put 1 (own 2 "name") (str 5)]
#guard is [] .void [put 1 (on 2 (nm 3 "other") [dot 4 "hp"]) (int 5)]
#guard is [] .void [put 1 (on 2 (nm 3 "Base") [dot 4 "total"]) (int 5)]
#guard is [] .void [put 1 (nm 2 "twin") (nm 3 "twin")]
-- The value wants the type of the place: `1` is a `float` here, `None` an `int?`.
#guard func [] .void [put 1 (on 2 (nm 3 "spot") [dot 4 "x"]) (int 5)] [5] = (.a .void, [some fltT])
#guard is [] .void [put 1 (nm 2 "maybe") (.literal (l 3) .none)]
#guard errs [] .void [put 1 (nm 2 "name") (int 3)] [("mismatch", 3)]
#guard errs [] .void [put 1 (nm 2 "nowhere") (int 3)] [("undeclared", 2)]
#guard errs [] .void [put 1 (on 2 (nm 3 "other") [dot 4 "nowhere"]) (int 5)] [("no_member", 4)]
-- What stands on the right is checked too where the left has an error.
#guard errs [] .void [put 1 (nm 2 "nowhere") (nm 3 "z")] [("undeclared", 2), ("undeclared", 3)]
-- A setter is a call, which can fail and let others run.
#guard is [] .void [put 1 (nm 2 "speed") (int 3)]
#guard is [] .void [put 1 (nm 2 "speed") (int 3) .plusEqual]

-- The same behind an interface, unless it has the property as `@readonly`, and for a static property.
#guard is [marked, vec] .void [put 1 (on 2 (x 3) [dot 4 "goal"]) (y 5)]
#guard is [marked] .void [put 1 (on 2 (x 3) [dot 4 "goal", dot 5 "x"]) (zero 6) .plusEqual]
#guard errs [marked] .void [put 1 (on 2 (x 3) [dot 4 "fixed"]) (on 5 (x 6) [dot 7 "points"])] [("not_writable", 2)]
#guard is [] .void [put 1 (nm 2 "level") (int 3) .plusEqual]
#guard is [] .void [put 1 (on 2 (nm 3 "Main") [dot 4 "level"]) (nm 5 "level")]

/-! ## What cannot be written (§3.5.5 point 1) -/

#guard errs [] .void [put 1 (nm 2 "LIMIT") (int 3)] [("not_writable", 2)]
#guard errs [] .void [put 1 (on 2 (aPos 3) [dot 10 "x"]) (zero 11)] [("not_writable", 2)]
#guard errs [strT] .void [put 1 (on 2 (x 3) [at_ 4 (int 5)]) (str 6)] [("not_writable", 2)]
#guard errs [] .void [put 1 (Lives.greet 2) (str 10)] [("not_writable", 2)]
#guard errs [intT] .void [put 1 (nm 2 "Main") (x 3)] [("not_writable", 2)]
#guard errs [intT] .void [put 1 (on 2 (x 3) [at_ 4 (int 5)]) (int 6)] [("not_iterable", 3)]

/-! ## Elements, and values of several parts -/

#guard is [] .void [put 1 (on 2 (nm 3 "floats") [at_ 4 (int 5)]) (zero 6)]
#guard is [] .void [put 1 (on 2 (nm 3 "twins") [at_ 4 (int 5)]) (nm 6 "twin")]
#guard is [] .void [put 1 (on 2 (nm 3 "ages") [at_ 4 (str 5)]) (int 6)]
#guard errs [] .void [put 1 (on 2 (nm 3 "ages") [at_ 4 (int 5)]) (int 6)] [("mismatch", 5)]
#guard is [] .void [put 1 (on 2 (nm 3 "ages") [at_ 4 (str 5)]) (int 6) .plusEqual]
#guard is [] .void [put 1 (on 2 (nm 3 "floats") [at_ 4 (int 5)]) (zero 6) .starEqual]
-- A name behind the dot is a key, unless a method has it (§3.5.2).
#guard is [] .void [put 1 (on 2 (nm 3 "ages") [dot 4 "x"]) (int 6)]
#guard is [] .void [put 1 (on 2 (nm 3 "ages") [dot 4 "x"]) (int 6) .plusEqual]
#guard is [.dict .variant intT] .void [put 1 (on 2 (x 3) [dot 4 "x"]) (int 6)]
#guard errs [.dict intT intT] .void [put 1 (on 2 (x 3) [dot 4 "x"]) (int 6)] [("mismatch", 4)]
-- A struct is made anew, and goes to where it was: a local, a member, an element.
#guard is [pos] .void [put 1 (on 2 (x 3) [dot 4 "x"]) (zero 5)]
#guard is [] .void [put 1 (on 2 (nm 3 "spot") [dot 4 "x"]) (zero 5) .plusEqual]
#guard is [.array pos] .void [put 1 (on 2 (x 3) [at_ 4 (int 5), dot 6 "x"]) (zero 7)]
#guard is [main] .void [put 1 (on 2 (nm 3 "crate") [dot 4 "item"]) (x 5)]
#guard is [crate, main] .void [put 1 (on 2 (x 3) [dot 4 "item"]) (y 5), put 6 (on 7 (x 8) [dot 9 "count"]) (int 10) .plusEqual]
#guard is [vec] .void [put 1 (on 2 (x 3) [dot 4 "x"]) (zero 5), put 6 (on 7 (x 8) [dot 9 "y"]) (zero 10) .minusEqual]
-- A part of something that has no value yet (§3.7.1 point 1).
#guard is [] .void [varT 1 "a" (ty 2 "Main"), put 3 (nm 4 "a") (nm 5 "twin"), do_ (a 6)]
#guard errs [] .void [varT 1 "a" (ty 2 "Crate"), put 3 (on 4 (a 5) [dot 6 "count"]) (int 7)] [("unassigned", 5)]

/-! ## `op=` (§3.5.5 point 3) -/

#guard is [intT] .void [put 1 (x 2) (int 3) .plusEqual]
#guard is [fltT] .void [put 1 (x 2) (int 3) .plusEqual]
#guard errs [intT] .void [put 1 (x 2) (zero 3) .plusEqual] [("mismatch", 3)]
#guard errs [intT] .void [put 1 (x 2) (str 3) .plusEqual] [("no_operator", 1)]
#guard errs [] .void [varT 1 "a" (ty 2 "Base"), put 3 (a 4) (int 5) .plusEqual] [("unassigned", 4)]
-- if x != None: x += 1. The old value is an `int`, and what is written an `int?` again.
#guard func [opt intT] .void [if_ 10 (isSome 13 (x 15)) [put 16 (x 17) (int 18) .plusEqual, do_ (x 19)]] [17, 19] = (.a .void, [some intT, some (opt intT)])

/-! ## Parts of what a test has shown (§3.7.1 point 4, §4.3.2 point 2) -/

-- if x != None: x.x = 1.0; x. It is a `Pos` still, and in `x` stands a `Pos?`.
#guard func [opt pos] .void [if_ 10 (isSome 13 (x 15)) [put 16 (on 17 (x 18) [dot 19 "x"]) (zero 20), do_ (x 21)]] [18, 21] = (.a .void, [some pos, some pos])
-- The same with a struct that holds an object, which the code keeps beside `x`.
#guard func [opt crate, main] .void
  [if_ 10 (isSome 13 (x 15)) [put 16 (on 17 (x 18) [dot 19 "item"]) (y 20), do_ (x 21), put 22 (on 23 (x 24) [dot 25 "count"]) (int 26) .plusEqual, do_ (x 27)]] [21, 27]
  = (.a .void, [some crate, some crate])
#guard is [opt crate, main, boolT] .void
  [if_ 10 (isSome 13 (x 15)) [if_ 30 (z 33) [put 16 (on 17 (x 18) [dot 19 "item"]) (y 20)], do_ (x 21)], set_ 40 "x" (.literal (l 42) .none)]

/-! ## Methods that change what they are called on (§3.5.5 point 2, §4.3.2 point 3) -/

/-- `e.append(a)` -/
def append (n : Nat) (e : Expr) (ls : List Link) (a : Expr) : Stmt := do_ (on n e (ls ++ [dot (n + 5) "append", call (n + 6) [arg a]]))
-- floats.append(1.0): shared, and it changes where it is. x.points.append(y): a copy, which goes back.
#guard is [] .void [append 1 (nm 2 "floats") [] (zero 8)]
#guard is [base, vec] .void [append 1 (x 2) [dot 3 "points"] (y 8)]
#guard is [.builtin .packedVector2Array, vec] .void [append 1 (x 2) [] (y 8)]
#guard errs [base, vec] .void [append 1 (x 2) [dot 3 "size_only"] (y 8)] [("not_writable", 3)]
-- const a = [0.0]; a.append(0.0). What a variable got from it can be asked for that, and fails later.
#guard errs [] .void [const_ 1 "a" (.array (l 2) [zero 3]), append 4 (nm 5 "a") [] (zero 8)] [("not_writable", 5)]
#guard errs [] .void [const_ 1 "a" (.array (l 2) [zero 3]), put 4 (on 5 (nm 6 "a") [at_ 7 (int 8)]) (zero 9)] [("not_writable", 6)]
#guard is [] .void [const_ 1 "a" (.array (l 2) [zero 3]), var_ 4 "b" (nm 5 "a"), append 6 (nm 7 "b") [] (zero 8)]
-- An interface can have both kinds, so its property has to be one that can be set.
#guard is [marked, vec] .void [append 1 (x 2) [dot 3 "points"] (y 8)]
#guard is [marked, vec] .void [put 1 (on 2 (x 3) [dot 4 "points", at_ 5 (int 6)]) (y 7)]
#guard is [marked] .void [put 1 (on 2 (x 3) [dot 4 "points", at_ 5 (int 6), dot 7 "x"]) (zero 8) .plusEqual]
#guard errs [marked, vec] .void [append 1 (x 2) [dot 3 "fixed"] (y 8)] [("not_writable", 3)]
#guard errs [marked, vec] .void [put 1 (on 2 (x 3) [dot 4 "fixed", at_ 5 (int 6)]) (y 7)] [("not_writable", 2)]

-- x.points.clear() changes the copy too, and size() does not. Neither is asked of the names in a list.
def told (n : Nat) (e : Expr) (ls : List Link) (x : String) : Stmt := do_ (on n e (ls ++ [dot (n + 5) x, call (n + 6) []]))
#guard is [base] .void [told 1 (x 2) [dot 3 "points"] "clear", told 11 (x 12) [dot 13 "size_only"] "size"]
#guard errs [base] .void [told 1 (x 2) [dot 3 "size_only"] "clear"] [("not_writable", 3)]
#guard errs [marked] .void [told 1 (x 2) [dot 3 "fixed"] "clear"] [("not_writable", 3)]
#guard is [marked] .void [told 1 (x 2) [dot 3 "points"] "clear", told 11 (x 12) [dot 13 "fixed"] "size"]

/-! ## What is part of a constant (§3.5.5 point 1) -/

/-- const a = [[0.0]] -/
def rows : Stmt := const_ 1 "a" (.array (l 2) [.array (l 3) [zero 4]])
#guard errs [] .void [rows, put 10 (on 11 (nm 12 "a") [at_ 13 (int 14), at_ 15 (int 16)]) (zero 17)] [("not_writable", 13)]
#guard errs [] .void [rows, put 10 (on 11 (nm 12 "a") [at_ 13 (int 14), at_ 15 (int 16)]) (zero 17) .plusEqual] [("not_writable", 13)]
#guard errs [] .void [rows, append 10 (nm 11 "a") [at_ 12 (int 13)] (zero 20)] [("not_writable", 12)]
#guard is [] .void [rows, var_ 10 "b" (on 11 (nm 12 "a") [at_ 13 (int 14)]), append 20 (nm 21 "b") [] (zero 28)]
#guard is [] .void [rows, do_ (on 11 (nm 12 "a") [at_ 13 (int 14), at_ 15 (int 16)])]

/-! ## A static property behind a value (§2.3 point 5) -/

-- (x).total = 1, (x).total += 1 and a read of it. What stands before the dot has a value and no name.
def behind (n : Nat) : Expr := on n (.paren (l (n + 1)) (x (n + 2))) [dot (n + 3) "total"]
#guard is [base] .void [put 1 (behind 2) (int 6)]
#guard is [base] .void [put 1 (behind 2) (int 6) .plusEqual]
#guard is [base] intT [ret 1 (behind 2)]
#guard errs [base] .void [put 1 (behind 2) (str 6)] [("mismatch", 6)]

/-! ## A write that is there, and once -/

/-- How often the code of `f` says `what`. -/
def says (ts : List View) (ss : List Stmt) (what : String) : Nat :=
  let text := ((written ts .void (body .void ss)).1.print.splitOn "contract f").getD 1 ""
  (text.splitOn what).length - 1
-- x[y] = 1.0 counts the place from the start once, and so do x[y] += 1.0 and x[y].x = 1.0 (§4.3.2 point 2).
def at_y (op : SyntaxKinds.AssignOp) (ls : List Link := []) : List Stmt := [put 1 (on 2 (x 3) (at_ 4 (y 5) :: ls)) (zero 9) op]
#guard says [.array fltT, intT] (at_y .equal) "indexFrom" = 1
#guard says [.array fltT, intT] (at_y .plusEqual) "indexFrom" = 1
#guard says [.array vec, intT] (at_y .equal [dot 6 "x"]) "indexFrom" = 1
#guard says [.array vec, intT] (at_y .plusEqual [dot 6 "x"]) "indexFrom" = 1
#guard says [.builtin .packedFloat32Array, intT] (at_y .plusEqual) "indexFrom" = 1
#guard says [.dict intT fltT, intT] (at_y .plusEqual) "op[direct dict.lock" = 1
#guard says [.dict strT fltT, intT] [put 1 (on 2 (x 3) [dot 4 "x"]) (zero 9) .plusEqual] "op[direct dict.lock" = 1
-- A static property that is written is written.
#guard says [base] [put 1 (behind 2) (int 6)] "swapIn static." = 1
#guard says [base] [put 1 (behind 2) (int 6) .plusEqual] "swapIn static." = 1
-- What changes a copy sets it, and what looks does not.
#guard says [base] [told 1 (x 2) [dot 3 "points"] "clear"] "op[ask object.set]" = 1
#guard says [base] [told 1 (x 2) [dot 3 "points"] "size"] "op[ask object.set]" = 0

/-! ## The order (§4.3.1, §4.3.2) -/

-- x = y: the old object goes at once. x.item = y: what held it goes with it.
#guard order (lives [crate, main] .void [put 1 (on 2 (x 3) [dot 4 "item"]) (y 5), do_ (Lives.greet 10)] [])
  ["x goes", "a call", "r1 goes", "it returns", "y goes"]

-- crate.count += 1: the new `Crate` moves to where the old one was. What is copied is the `item` that
-- both have.
def copies' (ts : List View) (ss : List Stmt) (what : String) : Nat :=
  let text := ((written ts .void (body .void ss)).1.print.splitOn "contract f").getD 1 ""
  (text.splitOn s!"value.copy[{what}]").length - 1
def copies (t : View) (ss : List Stmt) (what : String) : Nat := copies' [t] ss what
#guard copies intT [put 1 (on 2 (nm 3 "crate") [dot 4 "count"]) (int 5) .plusEqual] "Script2_29" = 0
#guard copies intT [put 1 (on 2 (nm 3 "crate") [dot 4 "count"]) (int 5) .plusEqual] "Script2_0" = 1

/-! ## What stands before the dot

A type has no value, and a call names nothing. Each says so, so a call behind either finds what it goes to. -/

def asks (what : String) (ts : List View) (s : Stmt) : Bool :=
  let (p, missing) := written ts .void (body .void [s])
  missing.isNone && (p.print.splitOn s!"op[ask {what}").length == 2
-- Task.delay(0.0)
#guard asks "task.delay" [] (do_ (on 1 (nm 2 "Task") [dot 3 "delay", call 4 [arg (zero 5)]]))
-- (x).append(0.0)
#guard asks "array.push[float]" [.array fltT] (do_ (on 1 (.paren (l 2) (x 3)) [dot 4 "append", call 5 [arg (zero 6)]]))

end Problems.Table.Places
