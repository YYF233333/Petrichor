import Front.Decls
import Front.Tree

/-
Where something stands, in whatever a call gives back, and why something has no
result.

A place is a piece of the source and a node in it. A piece is a declaration
without its bodies, or a body. All trees that C++ hands to a call are of one
piece or, for a file, of several, and `Syntax.Loc.id` counts in all trees of a
piece from the same node: the declaration's own, or the root of the body. So a
place holds as long as the piece stays as it is, whatever is written around it.
A name or an operator, which is a token and no node, is named through its node.
Bytes, lines and trivia never come up here: C++ turns a place into them with the
text that the trees are of.

The class of a file is a declaration like any other, `⟨file, 0⟩`, whose node is
the file's root. So an error in a file without any function has its place.

`Out` is the namespace of what the front end gives back.
-/

namespace Syntax
open SyntaxKinds
open Types (NameId)

/-! ## The nodes of a tree -/

def Raw.kind? : Raw → Option NodeKind
  | .node kind .. => some kind
  | .op _ => none

mutual

/-- The nodes of a tree by their ids, in preorder. -/
def Raw.nodes : Raw → List (UInt32 × Raw)
  | r@(.node _ loc _ _ _ _ _ parts) => (loc.id, r) :: Raw.allNodes parts
  | .op _ => []

def Raw.allNodes : List Raw → List (UInt32 × Raw)
  | [] => []
  | part :: rest => part.nodes ++ Raw.allNodes rest

end

/-- The node `id` in the trees of a piece. -/
def Raw.find (rs : List Raw) (id : UInt32) : Option Raw := (Raw.allNodes rs).lookup id

/-- The number at the front of the bytes. -/
def u32? : Bytes → Option UInt32
  | a :: b :: c :: d :: _ =>
    some (a.toUInt32 ||| b.toUInt32 <<< 8 ||| c.toUInt32 <<< 16 ||| d.toUInt32 <<< 24)
  | _ => none

/-- The kinds whose data is an `Ident`, there or lacking. -/
def writesIdent : NodeKind → Bool
  | .classNameClause | .annotation | .classDecl | .varDecl | .constDecl | .funcDecl | .signalDecl
  | .enumDecl | .enumValue | .payloadField | .structDecl | .interfaceDecl | .typeParam | .param
  | .namedAccessor | .forStmt | .lambda | .memberLink | .namedArg | .bindPattern | .fieldPattern => true
  | _ => false

/-- The name in the data of a node that writes an `Ident`. -/
def ident? (data : Bytes) : Option NameId :=
  if data.drop 4 == u32 noIndex then none else u32? data

/-- The name that a node writes. A file's is that of its `class_name`. -/
def Raw.name? : Raw → Option NameId
  | .node kind _ _ _ data _ _ parts =>
    match kind with
    | .file => parts.findSome? fun
      | .node .classNameClause _ _ _ data _ _ _ => ident? data
      | _ => none
    | .name => if data.head? == some ValueToken.identifier.code then u32? data.tail else none
    | .typeSegment => u32? data
    | _ => if writesIdent kind then ident? data else none
  | .op _ => none

/-- How many operators a node writes. -/
def Raw.operators : Raw → Nat
  | .node kind _ _ _ _ _ _ parts =>
    match kind with
    | .binaryChain => parts.countP fun | .op _ => true | _ => false
    | .unary | .assignStmt | .typeTest => 1
    | _ => 0
  | .op _ => 0

end Syntax

namespace Out
open Syntax SyntaxKinds Types
open Front (DeclView BodyId)

/-! ## Places -/

inductive Piece where
  | decl (d : DeclId)
  | body (b : BodyId)
  deriving DecidableEq, Repr, Inhabited

def Piece.file : Piece → UInt32
  | .decl d => d.file
  | .body b => b.owner.file

/-- A place in a piece. Ids are `Loc.id`. -/
inductive Spot where
  | node (id : UInt32)
  /-- The name that the node writes: an `Ident`, the name of a `TypeSegment`, all
  of an `Expr.name`, or a file's `class_name`. -/
  | name (id : UInt32)
  /-- The `i`-th operator that the node writes, from 0: of a `binary` any, of a
  `unary`, `assign` or `typeTest` the only one. -/
  | operator (id : UInt32) (i : UInt32)
  deriving DecidableEq, Repr, Inhabited

def Spot.id : Spot → UInt32
  | .node id | .name id | .operator id _ => id

structure Place where
  piece : Piece
  spot  : Spot
  deriving DecidableEq, Repr, Inhabited

/-- What stands in a scene or resource file, by its number in `Fact.saved`. -/
inductive SavedSpot where
  /-- A node, or a resource inside the file. -/
  | object (i : UInt32)
  /-- What is stored for the property or exported leaf `key` of an object. -/
  | given (i : UInt32) (key : String)
  /-- The signal or the method that a connection names. -/
  | signal (i : UInt32)
  | method (i : UInt32)
  /-- A member that an animation or a synchronizer names. -/
  | use (i : UInt32)
  deriving DecidableEq, Repr, Inhabited

/-- Where a report stands, and what else it points to. -/
inductive Stand where
  | code (at_ : Place)
  | saved (file : UInt32) (spot : SavedSpot)
  /-- The entry of the autoload `name` in project.godot. -/
  | autoload (name : NameId)
  deriving DecidableEq, Repr, Inhabited

/-- The place is in the trees. -/
def Spot.on (rs : List Raw) : Spot → Bool
  | .node id => (Raw.find rs id).isSome
  | .name id => ((Raw.find rs id).bind Raw.name?).isSome
  | .operator id i => (Raw.find rs id).any fun n => i.toNat < n.operators

/-- A place that a call can name without its tree: a declaration, by its name
where it has one, or a node of a body that the body's summary tells. -/
def Place.known (v : DeclView) (s : Place) : Bool :=
  match s.piece, s.spot with
  | .decl d, .name 0 => (v.decl? d).any (·.name.isSome)
  | .decl d, .node 0 => (v.decl? d).any (·.name.isNone)
  | .body b, .node id =>
    (v.item (.body b)).loads.any (·.2 == id) || (v.item (.body b)).creations.any (·.node == id)
  | _, _ => false

/-- The declaration `d`, at its name where it has one. -/
def declPlace (v : DeclView) (d : DeclId) : Place :=
  ⟨.decl d, if (v.decl? d).any (·.name.isSome) then .name 0 else .node 0⟩

/-- The place is in the trees `rs` of the call's own piece `p`, or is one that it
knows without. -/
def Place.on (v : DeclView) (p : Piece) (rs : List Raw) (s : Place) : Bool :=
  s.known v || (decide (s.piece = p) && s.spot.on rs)

/-- Of a place in a scene file or in project.godot, only C++ can tell that it is
there. -/
def Stand.on (v : DeclView) (p : Piece) (rs : List Raw) : Stand → Bool
  | .code s => s.on v p rs
  | .saved .. | .autoload _ => true

/-! ## Reasons -/

/-- Why something has no result: an error that somebody has reported. -/
inductive Reason where
  /-- This call reports an error there. -/
  | here (at_ : Place)
  /-- The item's answer failed (`Front.Item.failed`). The call that worked it out says
  why, so that following the items leads to the error. -/
  | item (i : Front.Item)
  /-- Something is missing in the source of this file, or was skipped, and the
  parser has reported it. -/
  | syntax (file : UInt32)
  deriving DecidableEq, Repr, Inhabited

end Out
