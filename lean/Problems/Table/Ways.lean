import Front.Check.Conv
import Front.Check.Sample

/-
Ways out in the code (`Front.Check.Emit`): blocks that end before anybody knows where they go
on, held to `Check.Fit`.
-/

namespace Problems.Table.Ways
open Check Types CoreK Out

def intT : Ty := .builtin .int
def boolT : Ty := .builtin .bool
def strT : Ty := .builtin .string

/-- `m` in a block, and its code. -/
def region (m : W Unit) : W Code := do
  let outer ← modifyGet (·.start)
  m
  (fun w => w.close outer (.values []) : W Code)

/-- The code goes on in a join after `e`, with a variable for each of `ts` that takes the place of the
name beside it. -/
def after (e : Code) (ways : List CoreE.Label) (ts : List (Ty × Option CoreE.EVar)) (args : List (List Code)) : W (List CoreE.EVar) := do
  let (l, _) ← modifyGet fun w => let (l, w) := w.way; ((l, ()), w)
  let ps ← ts.mapM fun (t, x) => do
    let i ← Sample.names.id t
    let y ← modifyGet (·.fresh "y" i)
    return (y, i, match x with | some x => CoreE.Hold.at x | none => .none)
  for (w, es) in ways.zip args do modify (·.lead w l es)
  modify (·.push (.next l ps e))
  return ps.map (·.1)

def leave : W CoreE.Label := modifyGet (·.leave)

/-- `if c: x = 1`, and then `x`. -/
def assigned : Vals [boolT, intT] → W (Val intT)
  | .cons c (.cons x .nil) => do
    let mut ways := []
    let outer ← modifyGet (·.start)
    let l ← leave
    let yes ← (fun w => w.close outer (.values []) : W Code)
    ways := [l]
    let outer ← modifyGet (·.start)
    let l ← leave
    let no ← (fun w => w.close outer (.values []) : W Code)
    ways := ways ++ [l]
    let e : Code := .case (.atom c.x.atom) [("true", [], yes), ("false", [], no)]
    let ys ← after e ways [(intT, none)] [[.atom (.lit (.int 1))], [.atom x.x.atom]]
    return .ofVar' _ { x.x with atom := .var (ys.headD 0) }

#guard (Sample.written assigned).2 = none

/-- `if c: return x`, and then `x`: nothing is written behind what has left. -/
def returned : Vals [boolT, strT] → W (Val strT)
  | .cons c (.cons x .nil) => do
    let outer ← modifyGet (·.start)
    modify (·.stop (.gap (.syntax 0) []))
    -- After the end of the block.
    let _ ← modifyGet (·.bind "z" 0 (.gap (.syntax 1) []))
    let yes ← (fun w => w.close outer (.values []) : W Code)
    let outer ← modifyGet (·.start)
    let l ← leave
    let no ← (fun w => w.close outer (.values []) : W Code)
    let _ ← after (.case (.atom c.x.atom) [("true", [], yes), ("false", [], no)]) [l] [] [[]]
    return x

-- The one gap is that of the `return`.
#guard ((returned (.cons (.bool true) (.cons (.lit _ (.str "a") 0) .nil)) {}).2.fold (.values [])).gaps.length = 1

end Problems.Table.Ways
