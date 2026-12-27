/-
Where in the source a step comes from: a node in the tree of a piece, which is a
declaration without its bodies, or one body. So a place stays as it is when only
the text around its piece changes. Lines come from the table that the artifact
has beside the program, made from the text that was compiled.

No rule reads a place, and a `Site` has one value in both semantics: a wrong one
can only make the report of an error name another place.
-/
module

public section

namespace CoreK

/-- Code that is checked as one body, and what it is of its owner. -/
inductive Role where
  | func
  /-- The initializer of a variable or constant, the default of a field, the
  number of a case. -/
  | init
  | default (param : Nat)
  | getter
  | setter
  /-- The arguments of an annotation, in source order. -/
  | annotation (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A place in a piece. Ids count the nodes in preorder from the piece's root. -/
inductive Spot where
  | node (id : UInt32)
  /-- The name that the node writes. -/
  | name (id : UInt32)
  /-- The `i`-th operator that the node writes, from 0: `a / b / c` is one node. -/
  | operator (id : UInt32) (i : UInt32)
  deriving DecidableEq, Repr, Inhabited

/-- A place in the file of the program's own unit. Text writes `put#func_14`,
`hp#getter_3_name`, `put#default0_7_1`, `Pose#decl_0`, or `ℓ` for none. -/
inductive Loc where
  /-- For what no source writes. -/
  | none
  /-- `decl` is the declaration's path in the file, as `Pose.tags`; the class of
  the file is `class`, which as a keyword names no declaration. Without a `role`
  the piece is the declaration itself. -/
  | code (decl : String) (role : Option Role) (spot : Spot)
  deriving DecidableEq, Repr, Inhabited

end CoreK
