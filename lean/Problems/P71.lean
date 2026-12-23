import Problems.FoldGoals
import Front.Check.Proof.FoldRow

namespace Problems.P71

theorem p71_rows : RowsGoal := Check.Row.fold_le

theorem p71_ops : OpsGoal := by
  constructor
  · intro a b
    refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · change (Check.Folding.checked (Ops.divisorOk b) "IntDivByZero" (Ops.divInt a b)).map Prod.fst = _
      unfold Check.Folding.checked
      split <;> rfl
    · change (Check.Folding.checked (Ops.divisorOk b) "IntDivByZero" (Ops.modInt a b)).map Prod.fst = _
      unfold Check.Folding.checked
      split <;> rfl
  · intro a b
    exact ⟨rfl, rfl⟩

/- Table/Fold.lean:263. This is the entire form from Language/Table.lean:440.
   The Some arm binds its payload to argument 1. No row is involved. -/
open Check

def unwrap : Form [.option int] int :=
  .case (.arg 0) (fun _ => .option) (.raise "UnwrapFailed" (.cons (.arg 1) .nil))

theorem p71_unwrap_counterexample (N : Names) :
    unwrap.fold N [.some .later] = .not .later := by rfl

/-- The extra premise needed for the table is a different reading of an arm binding
at Fold.lean:102. It is false for the frozen evaluator. -/
theorem p71_unwrap_under (N : Names)
    (read : (Form.arg (Γ := [.option int, int]) (t := int) 1 (by rfl)).eval N
      [⟨.some .later, .constant⟩, ⟨.later, .constant⟩] =
      .ok (.later, [⟨.some .later, .constant⟩, ⟨.later, .constant⟩])) :
    unwrap.fold N [.some .later] = .known .later := by
  exact (congrArg (fun res : Except Stop (Front.ConstVal × List Operand) =>
    match res with
    | .ok (v, _) => Folded.known v
    | .error e => Folded.not e) read)

end Problems.P71
