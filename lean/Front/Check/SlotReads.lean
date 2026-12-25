import Front.Check.Backing
import Front.Check.Place

/-
The slots that the code of an accessor reads itself (§2.2 point 4, `Front.Summary.reads`).

Whose code gets to a slot, `accessorFor` says. Here is the rest: at which names of a body the value is read, and which of
these are the property of this very object or class. A name that is only written is no read, but one that is changed in part
or by an operator is.
-/

namespace Check
open Types Out Syntax SyntaxKinds
open Front (DeclView BodyId)

namespace SlotReads

/-- A name in the code whose value is read. -/
structure Use where
  node   : UInt32
  /-- What stands before its dot. None for a bare name and one behind `self`. -/
  behind : Option UInt32 := none

mutual

/-- `set`: what `r` names is only written. What stands before its last name is read all the same. The code of a lambda is not
that of the function around it. -/
def node (set : Bool) : Raw → List Use
  | .slots kind _ loc _ data a b c d e =>
    if kind = .lambda then []
    else if kind = .name then if set then [] else [{ node := loc.id }]
    else if kind = .paren then part set a
    else if kind = .assignStmt then part (data matches .assign .equal) a ++ part false b
    else part false a ++ part false b ++ part false c ++ part false d ++ part false e
  | .list kind _ _ _ _ items => if kind = .postfixChain then chain set none items else each items
  | .chain _ first rest => node false first ++ operands rest

def part (set : Bool) : Option Raw → List Use
  | some r => node set r
  | none => []

/-- The links behind `before`. -/
def chain (set : Bool) (before : Option Raw) : List Raw → List Use
  | [] => []
  | r :: rs =>
    let behind := before.bind fun b => if b.kind = .selfExpr then none else some b.loc.id
    let own : List Use := if r.kind = .memberLink && !(set && rs.isEmpty) then [{ node := r.loc.id, behind }] else []
    own ++ node false r ++ chain set (some r) rs

def each : List Raw → List Use
  | [] => []
  | r :: rs => node false r ++ each rs

def operands : List (BinaryOp × Raw) → List Use
  | [] => []
  | (_, r) :: rs => node false r ++ operands rs

end

/-- The variable whose slot is read there, by what the check of `b` has left in `s`. -/
def Use.slot? (v : DeclView) (b : BodyId) (s : St) (u : Use) : Option DeclId := do
  let .ok (.decl d _) := (s.slot u.node).thing | none
  let e ← v.decl? d
  if e.kind != .var || (e.getter.isNone && e.setter.isNone) then none
  -- Behind the name of a class it is the slot only if that is the one which declares it. A value has a slot of its own.
  if let some n := u.behind then
    let k ← match (s.slot n).thing with
      | .ok (.type (.type (.cls (.script k) _))) | .ok (.type (.decl k _)) => some k
      | _ => none
    if e.parent != some k then none
  if ((accessorFor (σ := Unit) b d).run v ()).1 matches .ok true then return d else none

end SlotReads

/-- The variables whose slots the body `b` reads itself, each once. `t` is the tree whose nodes `s` speaks of (`runIn`). -/
def slotReads (v : DeclView) (b : BodyId) (t : b.role.Tree) (s : St) : List DeclId :=
  (((b.role.raws t).flatMap (SlotReads.node false)).filterMap (·.slot? v b s)).eraseDups

end Check
