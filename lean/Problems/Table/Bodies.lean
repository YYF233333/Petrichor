import Problems.Table.Loops
import Problems.Table.Loans

/-
Bodies made at random from assignments, tests, branches, loops and ways out of them, on locals that
hold objects or may hold none. Where the checker finds no error, `Check.Fit` has to accept the code:
the places of holdings where ways meet, and at the heads of loops, are hard to see through by hand.
-/

namespace Problems.Table.Bodies
open Check Out Types Syntax Problems.Table.Walk Problems.Table.Calls Problems.Table.Tests Problems.Table.Flow Problems.Table.Places Problems.Table.Loops
open Problems.Table.Loans (Dice)

/-- The numbers that are rolled, and that of the next node. -/
abbrev Gen := StateM (Dice × Nat)

def roll (n : Nat) : Gen Nat := modifyGet fun (d, k) => let (i, d) := d.roll n; (i, (d, k))
/-- Room for one expression or statement. -/
def node : Gen Nat := modifyGet fun (d, k) => (k, (d, k + 12))

/-- `x` and `y` are `Main?`, `z` is a `bool`, `a` a `Main`, `b` an `Array[Main]`. -/
def maybe : Gen Expr := do
  let n ← node
  return match ← roll 6 with
  | 0 => .literal (l n) .none
  | 1 => new n
  | 2 => nm n "twin"
  | 3 => nm n "a"
  | 4 => nm n "x"
  | _ => nm n "y"

def sure : Gen Expr := do
  let n ← node
  return match ← roll 6 with
  | 0 | 1 => new n
  | 2 => nm n "twin"
  | 3 => on n (nm (n + 1) "a") [dot (n + 2) "twin"]
  | 4 => nm n "x"
  | _ => nm n "y"

def test : Nat → Gen Expr
  | 0 => do return nm (← node) "z"
  | d + 1 => do
    let n ← node
    match ← roll 9 with
    | 0 | 1 => return isNone n (nm (n + 3) "x")
    | 2 | 3 => return isSome n (nm (n + 3) "y")
    | 4 => return bin n (← test d) .and (← test d)
    | 5 => return bin n (← test d) .or (← test d)
    | 6 => return .unary (l n) .not (← test d)
    | 7 => return bool n
    | _ => return nm n "z"

mutual

def stmts : Nat → Nat → Bool → Gen (List Stmt)
  | 0, _, _ => return []
  | d + 1, k, inLoop => do match k with
    | 0 => return []
    | 1 => return [← stmt d inLoop]
    | 2 => return [← stmt d inLoop, ← stmt d inLoop]
    | _ => return [← stmt d inLoop, ← stmt d inLoop, ← stmt d inLoop]

def stmt : Nat → Bool → Gen Stmt
  | 0, _ => assign
  | d + 1, inLoop => do
    let n ← node
    match ← roll 14 with
    | 0 | 1 | 2 | 3 => assign
    | 4 => return do_ (Lives.greet n)
    | 5 => return do_ (nm n (if (← roll 2) = 0 then "x" else "a"))
    | 6 | 7 | 8 =>
      let e ← test 2
      let yes ← stmts d ((← roll 3) + 1) inLoop
      let no ← if (← roll 2) = 0 then some <$> stmts d (← roll 3) inLoop else pure none
      return if_ n e yes no
    | 9 | 10 => return while_ n (← test 2) (← stmts d ((← roll 3) + 1) true)
    | 11 =>
      let e : Expr := match ← roll 3 with | 0 => nm (n + 4) "b" | 1 => int (n + 4) | _ => arr (n + 4) [new (n + 5)]
      return for_ n e (← stmts d ((← roll 3) + 1) true)
    | 12 => if inLoop then return if (← roll 2) = 0 then break_ n else continue_ n else assign
    | _ => return if (← roll 4) = 0 then ret n else do_ (nm n "y")

def assign : Gen Stmt := do
  let n ← node
  match ← roll 5 with
  | 0 => return set_ n "a" (← sure)
  | 1 | 2 => return set_ n "x" (← maybe)
  | _ => return set_ n "y" (← maybe)

end

def body (seed : Nat) : List Stmt :=
  ((do return (← stmts 4 3 false) ++ (← stmts 4 3 false) : Gen (List Stmt)).run ({ seed := .ofNat (seed * 7919 + 13) }, 100)).1

def types : List View := [opt main, opt main, boolT, main, .array main]
def seeds : List Nat := List.range 400
def results : List Is := seeds.map fun i => (func types .void (body i)).1

/-- The ones whose code does not keep the rules, or that need something that nobody has written. -/
def bad : List Nat := (seeds.zip results).filterMap fun (i, r) => match r with | .a _ | .err _ => none | _ => some i
#guard bad = []
-- More than a third have no error, so there is something to hold to the rules.
#guard (results.filter fun | .a _ => true | _ => false).length > 130

end Problems.Table.Bodies
