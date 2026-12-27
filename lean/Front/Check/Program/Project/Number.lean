module

public import Front.TreeDecode

public section

/-
The numbers of a tree. `Grammar.read` gives each node a number of its own, in no order that says
something. The checks want those of `Syntax.Raw.Valid`: in preorder, and nodes and words counted
from the root of the tree. The numbers of a part of a tree are then those that it has in the whole,
less that of its root.
-/

namespace Syntax
open SyntaxKinds

def Data.from_ (first : UInt32) : Data → Data
  | .name (some n) => .name (some { n with token := n.token - first })
  | data => data

mutual

/-- The tree with its first node as `id`, and the next number. `first` is the word from which its words
are counted. -/
def Raw.number (first : UInt32) : Raw → UInt32 → Raw × UInt32
  | .slots kind form loc attrs data a b c d e, id =>
    let (a, next) := Raw.numberSlot first a (id + 1)
    let (b, next) := Raw.numberSlot first b next
    let (c, next) := Raw.numberSlot first c next
    let (d, next) := Raw.numberSlot first d next
    let (e, next) := Raw.numberSlot first e next
    (.slots kind form ⟨id, loc.first - first, loc.stop - first, loc.damaged⟩ attrs (data.from_ first) a b c d e, next)
  | .list kind form loc attrs data items, id =>
    let (items, next) := Raw.numberItems first items (id + 1)
    (.list kind form ⟨id, loc.first - first, loc.stop - first, loc.damaged⟩ attrs (data.from_ first) items, next)
  | .chain loc one rest, id =>
    let (one, next) := Raw.number first one (id + 1)
    let (rest, next) := Raw.numberOperands first rest next
    (.chain ⟨id, loc.first - first, loc.stop - first, loc.damaged⟩ one rest, next)

def Raw.numberSlot (first : UInt32) : Option Raw → UInt32 → Option Raw × UInt32
  | none, id => (none, id)
  | some part, id => let (part, next) := Raw.number first part id; (some part, next)

def Raw.numberItems (first : UInt32) : List Raw → UInt32 → List Raw × UInt32
  | [], id => ([], id)
  | item :: rest, id =>
    let (item, next) := Raw.number first item id
    let (rest, next) := Raw.numberItems first rest next
    (item :: rest, next)

def Raw.numberOperands (first : UInt32) : List (BinaryOp × Raw) → UInt32 → List (BinaryOp × Raw) × UInt32
  | [], id => ([], id)
  | (op, operand) :: rest, id =>
    let (operand, next) := Raw.number first operand id
    let (rest, next) := Raw.numberOperands first rest next
    ((op, operand) :: rest, next)

end

/-- The tree with its nodes and words counted from its root. -/
def Raw.alone (r : Raw) : Raw := (r.number r.loc.first 0).1

end Syntax
