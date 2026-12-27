module

public import CoreK.Loc
public import Types

public section

/- A location used by both the front end and the emitter. Only the checker
needs the source tree to interpret the node number. -/

namespace Front
open Types

/- What a body is of its owner. -/
export CoreK (Role)

structure BodyId where
  owner : DeclId
  role  : Role
  deriving DecidableEq, Repr, Inhabited

end Front

namespace Out
open Types
open Front (BodyId)

inductive Piece where
  /-- Also of a directive among its members (`Front.Directive`). -/
  | decl (d : DeclId)
  | body (b : BodyId)
  deriving DecidableEq, Repr, Inhabited

def Piece.file : Piece → UInt32
  | .decl d => d.file
  | .body b => b.owner.file

/- A node in a piece, or a name or an operator that it writes. Ids are
`Syntax.Loc.id`. The name of a node is an `Ident`, that of a `TypeSegment`, all
of an `Expr.name`, or a file's `class_name`. A `binary` writes one or more
operators, a `unary`, an `assign` and a `typeTest` one. -/
export CoreK (Spot)

structure Place where
  piece : Piece
  spot  : Spot
  deriving DecidableEq, Repr, Inhabited

end Out
