module

public import Front.Check.Decl.Omitted
public import Front.Check.Legal

public section

/-
The items that the checks of declarations answer, for the call `Front.DeclView.workItem`. The
headers have theirs in `Front.DeclView.header?`, and what rests on a value waits for the parts
that check expressions.
-/

namespace Check
open Out Types
open Front (DeclView Item)

/-- What a judge found, as the answer to an item. -/
def answerOf {i : Item} {α : Type} (failed : i.Ans) (of : α → i.Ans) : Except Reason α × List Diag → Answer i
  | (.ok a, diags) => { ans := of a, diags }
  -- A part that is not written yet, and not a mistake in the program.
  | (.error (.here p), diags) => { ans := failed, diags, because := if diags.any (·.issue matches .internal _) then [.internal p] else [] }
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

end Check
