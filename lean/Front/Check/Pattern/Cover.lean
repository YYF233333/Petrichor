import Front.Check.Read
import Front.Check.FoldRow
import Types.Dec.Cover

/- The columns of the pattern matrix (§3.8). The matrix sees only tags.
In particular a test that must run can tell it nothing about coverage. -/

namespace Check.Matching
open Types Out
open Types.Match (Tag Pat Split)
open Front (ConstVal)

def reason : View := .enum_ (.script Front.cancelReason) []

/-- The constructors and their fields, in declaration order. An open enum has
no closed list even when all the names in the API are known. -/
def cases : View → Option (List (Tag × List View))
  | .builtin .bool => some [(.bool false, []), (.bool true, [])]
  | .option t => some [(.none, []), (.some, [t])]
  | .result t u => some [(.ok, [t]), (.err, [u])]
  | .settled t => some [(.finished, if t == .void then [] else [t]), (.cancelled, [reason])]
  | _ => none

/-- Numbered cases, with each alias after the first left out. -/
def numbers (c : Cx) (e : UInt32) (d : DeclId) : Judge St (List Int64) := do
  if (← decl? d).any (·.payload) then unwritten "patterns on enums with fields" (c.at_ e)
  return ((← Read.numbers d).map (·.2)).eraseDups

def enums (c : Cx) (e : UInt32) : View → Judge St (List (DeclId × List Int64))
  | .enum_ (.script d) _ => do return [(d, ← numbers c e d)]
  | .option t => enums c e t
  | .result t u => do return (← enums c e t) ++ (← enums c e u)
  | .settled t => do return (← enums c e t) ++ [(Front.cancelReason, ← numbers c e Front.cancelReason)]
  | _ => return []

def split (domain : List (DeclId × List Int64)) : Split View
  | .enum_ (.script d) _ => (domain.lookup d).map (·.map fun n => (.number n, []))
  | t => cases t

/-- Project a constant onto the tags of its position. Keep the tags around
an open column (`Some(1)`) for the size calculation. Which enum number
a value takes depends on the chosen comparison, including Variant kinds. -/
def known (cs : Split View) : View → ConstVal → (ConstVal → Bool) → Pat
  | .builtin .bool, .bool b, _ => .tag (.bool b) []
  | .option _, .none, _ => .tag .none []
  | .option t, .some v, hit => .tag .some [known cs t v (hit ∘ ConstVal.some)]
  | .result t _, .ok v, hit => .tag .ok [known cs t v (hit ∘ ConstVal.ok)]
  | .result _ u, .err v, hit => .tag .err [known cs u v (hit ∘ ConstVal.err)]
  | t@(.enum_ e _), _, hit =>
    let found := (cs t).bind fun tags => tags.find? fun
      | (.number i, _) => hit (.enum_ e i)
      | _ => false
    match found with | some (g, _) => .tag g [] | none => .other
  | _, _, _ => .other

/-- Equality aligns the outer optional layers before it compares the
payload. Project a value at the depth of the subject. -/
def compared (cs : Split View) (t u : View) (v : ConstVal) (hit : ConstVal → Bool) : Pat :=
  let a := t.peel.1
  let b := u.peel.1
  remove (b - a) (Folding.align (a - b) v)
where
  remove : Nat → ConstVal → Pat
    | 0, x => known cs t x hit
    | n + 1, .some x => remove n x
    | _, _ => .other

abbrev Evidence := Split View → Judge St Pat

/-- The first branch that leaves no way past the match. Compute the limit
once over all unguarded alternatives, including those after that branch. -/
def lastBranch (c : Cx) (e : UInt32) (rows : List (Nat × Evidence)) : Judge St (Option Nat) := do
  let t ← look (.type e)
  let cs := split (← enums c e t)
  let rows ← rows.mapM fun (i, row) => do return (i, ← row cs)
  match Match.cover cs t rows with
  | .covered k => return some k
  | .missing _ | .large =>
    if t matches .option _ | .result .. | .settled _ | .enum_ .. then
      .refuse (.notExhaustive []) (c.at_ e)
    return none

end Check.Matching
