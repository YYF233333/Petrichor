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

/-- Whether `one` is `other`, whatever type they name. -/
def sameSign : Op → Op → Bool
  | .is _, .is _ | .isNot _, .isNot _ | .as _, .as _ => true
  | one, other => one == other

/-- Whether the questions tell which of the two is applied first, or both ways always give the same. -/
def told (first second : Op) : Bool :=
  (beside ++ besideStops.map (·.beside)).any (fun row => row.1 == first && row.2.any fun one => sameSign one.1 second) ||
  alike.any (fun row => row.1 == first && row.2.contains second) ||
  match first, second with
  | .between word, .between sign => (word == "in" || word == "not in") && beforeIn.contains sign
  | .before sign, .is _ | .before sign, .isNot _ => beforeIs.contains sign
  | _, _ => false

/-- The operators of the table that can have another one behind their operand. A type stands behind `is` and `as`, and ends there. -/
def firsts : List Op := (Grammar.table.filterMap opOf).filterMap fun
  | .is _ | .isNot _ | .as _ => none
  | .if_ => some .else_
  | one => some one

/-- Each two operators of the table are asked about, but for the links and `await`, which have questions of their own. One that stands
before its operand cannot stand behind another operand. -/
theorem every_two_told :
    firsts.all (fun first => (Grammar.table.filterMap opOf).all fun second => second matches .before _ || told first second) := by
  decide +kernel

/-- For each two operators for which some values tell the order, the one that binds tighter by the table, or else the first one, is
applied first, as in Godot. -/
theorem order_as_asked {gives : Question → String} (h : EachTwo gives) (row : Beside × Nat) (m : row ∈ beside.zipIdx) :
    gives (.script (20000 + row.2) (besideScript row.1)) =
      String.join (row.1.2.map fun (second, _) => if firstFirst row.1.1 second then "1" else "2") :=
  h.says row m

/-- And where one of the two ways stops with an error. -/
theorem order_as_asked_stops {gives : Question → String} (h : EachTwoStops gives) (row : Stops × Nat) (m : row ∈ besideStops.zipIdx) :
    gives (.script (20050 + row.2) (besideScript row.1.beside)) =
      String.join (row.1.beside.2.map fun (second, _) => if firstFirst row.1.1 second then "1" else "2") :=
  h.says row m

end Basis
