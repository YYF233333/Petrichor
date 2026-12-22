import Migrate.Solve
import Problems.Table.Project
import CheckTotal

/-! Rounds of migration. The facts are those of the GDScript text above each
block. `run` keeps one set of facts for all rounds, which is right where no
value's type depends on a choice. -/

namespace Problems
open Types SpecAudit Migrate

def facts (kinds : List Kind) (uses : List (Slot × Fact)) : Facts :=
  ⟨kinds.toArray, (uses.map fun u => ⟨u.1, u.2⟩).toArray⟩
def fresh (F : Facts) : Array Choice := Array.replicate F.kinds.size .undecided

/-- The choices when the run is over, within `n` rounds. -/
def run (F : Facts) : Nat → Array Choice → Option (List Choice)
  | 0, _ => none
  | n + 1, a =>
    match round G F a with
    | none => some a.toList
    | some b => run F n b
def solved (kinds : List Kind) (uses : List (Slot × Fact)) : Option (List Choice) :=
  let F := facts kinds uses
  run F (3 * kinds.length + 4) (fresh F)

abbrev el (t : Ty) : Fact := .put .elem t
def oneOf (uses : List Fact) : Option (List Choice) := solved [.array] (uses.map (0, ·))

-- var a = [1, 2]
#guard oneOf [el int, el int] = some [.typed (arr int)]
-- var a = []: nothing is known to go in
#guard oneOf [] = some [.bare]
-- var a = [1, 2.5]: `1` would turn into `1.0`
#guard oneOf [el int, el flt] = some [.bare]
-- var a = [$Button, $Node2D]: the nearest class
#guard oneOf [el Button, el Node2D] = some [.typed (arr Node)]
#guard oneOf [el Button, el Res] = some [.typed (arr Obj)]
#guard oneOf [el A, el B] = some [.typed (arr Node)]
-- `Box[I]` is the nearest class, but an interface occurs in it.
#guard oneOf [el BoxI1, el BoxI2] = some [.typed (arr Node)]
#guard oneOf [el IntBox, el (Box int)] = some [.typed (arr (Box int))]
-- var a = [preload("b.tscn"), preload("n.tscn")]
#guard oneOf [el (scene Button), el (scene Node2D)] = some [.typed (arr (scene Node))]
#guard oneOf [el (scene Button), el Res] = some [.typed (arr Res)]
-- var a = [node_or_null, other_or_null]
#guard oneOf [el (opt Button), el (opt Node2D)] = some [.typed (arr (opt Node))]
-- `Node` into `Node?` is a conversion, not `⊑`.
#guard oneOf [el Node, el (opt Node)] = some [.bare]
-- Types that a container shared with the host cannot hold, and `Variant`.
#guard oneOf [el (opt int)] = some [.bare]
#guard oneOf [el (Pair int int)] = some [.bare]
#guard oneOf [el var] = some [.bare]
#guard oneOf [el (arr int)] = some [.typed (arr (arr int))]
#guard oneOf [el (arr int), el (arr flt)] = some [.bare]
-- Functions of two signatures.
#guard oneOf [el (fn [int]), el (fn [int])] = some [.typed (arr (fn [int]))]
#guard oneOf [el (fn [Node]), el (fn [Node2D])] = some [.bare]
-- untyped(a)
#guard oneOf [el int, .escapes] = some [.bare]
-- takes_ints(a), for func takes_ints(x: Array[int])
#guard oneOf [el int, .held (arr int)] = some [.typed (arr int)]
#guard oneOf [.held (arr int)] = some [.typed (arr int)]
-- takes_nodes(a), a.append(button): one container has one type
#guard oneOf [el Button, .held (arr Node)] = some [.typed (arr Node)]
#guard oneOf [el Node, .held (arr Button)] = some [.bare]
#guard oneOf [.held (arr Button), .held (arr Node2D)] = some [.bare]

-- var a = [1]; var b = a; b.append(2)
#guard solved [.array, .array] [(0, el int), (0, .same 1), (1, el int)] =
  some [.typed (arr int), .typed (arr int)]
-- the same, and untyped(b)
#guard solved [.array, .array] [(0, el int), (0, .same 1), (1, .escapes)] = some [.bare, .bare]
#guard solved [.array, .array] [(0, el Button), (0, .same 1), (1, el Node2D)] =
  some [.typed (arr Node), .typed (arr Node)]
-- var a = [1]; var b = []: slots without a link do not touch
#guard solved [.array, .array] [(0, el int)] = some [.typed (arr int), .bare]

-- var d = {"a": 1}; d[&"b"] = 2: the key would turn into a String
#guard solved [.dict] [(0, .put .key str), (0, .put .val int)] = some [.typed (.dict str int)]
#guard solved [.dict] [(0, .put .key str), (0, .put .key name), (0, .put .val int)] = some [.bare]
#guard solved [.dict] [(0, .put .key str)] = some [.bare]
#guard solved [.dict] [(0, .put .key var), (0, .put .val int)] = some [.bare]
#guard solved [.dict] [(0, .put .key str), (0, .put .val var)] = some [.bare]
#guard solved [.dict] [(0, .put .key bareArr), (0, .put .val int)] = some [.bare]

-- Single rounds. What waits for an undecided slot stays undecided, and is bare
-- once nothing is undecided but it still waits.
-- var a = []; var b = []; a.append(b[0]); b.append(1)
def first : Facts := facts [.array, .array] [(0, .open_), (1, el int)]
#guard round G first (fresh first) = some #[.undecided, .typed (arr int)]
def second : Facts := facts [.array, .array] [(0, el int), (1, el int)]
#guard round G second #[.undecided, .typed (arr int)] = some #[.typed (arr int), .typed (arr int)]
#guard round G second #[.typed (arr int), .typed (arr int)] = none
-- `first` again without `b`'s type reaching `a`: nothing changes any more, so
-- the slot that waits is settled.
#guard round G first #[.undecided, .typed (arr int)] = some #[.bare, .typed (arr int)]
-- A choice only moves up, even when the evidence for it is gone.
#guard round G (facts [.array] [(0, el Button)]) #[.typed (arr Node)] = none
#guard round G (facts [.array] [(0, .open_)]) #[.typed (arr int)] = some #[.bare]
#guard round G (facts [.array] [(0, el int)]) #[.bare] = none

/-! 100000 slots in one chain of assignments, and 100000 values in one slot. Time
that grows with the square of either does not finish within the limit. -/

def chain : Facts :=
  ⟨Array.replicate 100000 .array,
    ((Array.range 99999).map fun s => ⟨s, .same (s + 1)⟩).push ⟨0, el int⟩⟩
#guard round G chain (fresh chain) = some (Array.replicate 100000 (.typed (arr int)))
def many : Facts :=
  ⟨#[.array], (Array.range 100000).map fun i => ⟨0, el (if i % 2 = 0 then Button else Node2D)⟩⟩
#guard round G many #[.undecided] = some #[.typed (arr Node)]

#eval CheckTotal.assertCleanClosure [``Migrate.round] [`Types, `Migrate]

end Problems
