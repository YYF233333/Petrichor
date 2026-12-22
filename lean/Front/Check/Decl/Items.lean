import Front.Check.Decl.Omitted
import Front.Check.Decl.Arguments
import Front.Check.Legal

/-
The items that the checks of declarations answer, for the call `Front.DeclView.workItem`. The
headers have theirs in `Front.DeclView.header?`, and what rests on a value waits for the parts
that check expressions.
-/

namespace Check
open Out Types
open Front (DeclView Item Part Written)

/-- What a judge found, as the answer to an item. -/
def answerOf {i : Item} {α : Type} (failed : i.Ans) (of : α → i.Ans) : Except Reason α × List Diag → Answer i
  | (.ok a, diags) => { ans := of a, diags }
  -- A reason that is its own report needs no other.
  | (.error (.here _), diags) => { ans := failed, diags }
  | (.error r, diags) => { ans := failed, diags, because := [r] }

def declItem (v : DeclView) : (i : Item) → i.Source → Option (Answer i)
  | .legal d, h => some (solveLegal v d h)
  | .const c, none => some (answerOf .failed (fun n => .value (.int n)) ((number_2_1_4_1 (σ := Unit) c).run v ()))
  | .type d p, .omitted at_ => some (solveOmitted v d p at_)
  | .type d (.param i), .inferred _ => do
    -- The method that it stands for comes before the default (§3.2.2).
    let e ← v.decl? d
    match (given_3_2_2 (σ := Unit) d e (.param i)).run v () with
    | (.ok none, _) => none
    | found => some (answerOf none id found)
  | _, _ => none

/-- `type d p` for the `p` that the `i`-th annotation of `d` tells, `@parent(arg)` or `@owner(arg)`. -/
def solveRelated (v : DeclView) (d : DeclId) (p : Part) (i : Nat) (arg : Syntax.Expr) : Answer (.type d p) :=
  let (ans, r) := v.solveType d p (.ofArg Front.Word.preload arg)
  { ans, diags := r.errors.map fun (n, why) => ofWhy (.body ⟨d, .annotation i⟩) n why, because := r.because }

end Check
