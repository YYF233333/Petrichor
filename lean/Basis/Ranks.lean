import Basis.EngineRanks
import Grammar.Ranks

/-! The table of 01 §1.5 has the order in which Godot applies its operators. -/

namespace Basis
open Order

/-- A row of the table as an operator that Godot was asked about. Links and `await` stand in no question. -/
def opOf (row : Grammar.Row) : Option Op :=
  match row.role with
  | .between _ => some (.between (" ".intercalate row.words))
  | .before _ => some (.before (" ".intercalate row.words))
  | .test false => some (.is "int")
  | .test true => some (.isNot "int")
  | .choice => some .if_
  | .cast => some (.as "int")
  | .link | .await => none

/-- The ranks of the table are those by which the answers come out. -/
theorem ranks_of_table : Grammar.table.all (fun row => (opOf row).all (·.rank == row.rank)) := by decide

/-- Every operator of the table but the links and `await` stands in the questions, as the first and as the second one. -/
theorem table_asked : Grammar.table.all (fun row => (opOf row).all fun op =>
    (beside.any (·.1 == op) || op matches .is _ | .isNot _ | .as _ | .if_) && beside.any (·.2.any (·.1.rank == op.rank) || op matches .before _)) := by decide

/-- For each two operators for which some values tell the order, the one that binds tighter by the table, or else the first one, is
applied first, as in Godot. -/
theorem order_as_asked {gives : Question → String} (h : EachTwo gives) (row : Beside × Nat) (m : row ∈ beside.zipIdx) :
    gives (.script (20000 + row.2) (whichScript (row.1.2.map fun (second, values) => lineOf (groupings row.1.1 second) values))) =
      String.join (row.1.2.map fun (second, _) => if firstFirst row.1.1 second then "1" else "2") :=
  h.says row m

end Basis
