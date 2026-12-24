import Migrate.Solve
import SpecAudit.Dec.Project
import CheckTotal

/-! Rounds of migration. The facts are those of the GDScript text above each
block. `run` keeps one set of facts for all rounds, which is right where no
value's type depends on a choice. -/

namespace SpecAudit.Dec
open Types SpecAudit Migrate

def facts (n : Nat) (uses : List (Slot × Fact Slot)) : Facts Unit :=
  ⟨n, (uses.map fun u => ⟨u.1, u.2, ()⟩).toArray⟩
def fresh (F : Facts Unit) : Array Choice := Array.replicate F.size .undecided

/-- The choices when the run is over, within `n` rounds. -/
def run (F : Facts Unit) : Nat → Array Choice → Option (List Choice)
  | 0, _ => none
  | n + 1, a =>
    match round G F a with
    | none => some a.toList
    | some b => run F n b
def solved (n : Nat) (uses : List (Slot × Fact Slot)) : Option (List Choice) :=
  run (facts n uses) (4 * n + 6) (fresh (facts n uses))

/-- One slot. -/
def alone (fs : List (Fact Slot)) : Option (List Choice) := solved 1 (fs.map (0, ·))
abbrev is (t : Ty) : Option (List Choice) := some [.typed t]
abbrev isVariant : Option (List Choice) := some [.variant]

/-- A value goes in; an item goes into the container. -/
abbrev w (t : Ty) : Fact Slot := .put .whole (.of t)
abbrev el (t : Ty) : Fact Slot := .put .elem (.of t)
abbrev lit : Fact Slot := .fresh .array
abbrev bareDict : Ty := .builtin .bareDict

/-! ## A variable that starts as an array -/

-- var a = [1, 2]
#guard alone [lit, el int, el int] = is (arr int)
-- var a = []: nothing is known to go in
#guard alone [lit] = is bareArr
-- var a = [1, 2.5]: `1` would turn into `1.0`
#guard alone [lit, el int, el flt] = is bareArr
-- var a = [$Button, $Node2D]: the nearest class
#guard alone [lit, el Button, el Node2D] = is (arr Node)
#guard alone [lit, el Button, el Res] = is (arr Obj)
#guard alone [lit, el A, el B] = is (arr Node)
-- `Box[I]` is the nearest class, but an interface occurs in it.
#guard alone [lit, el BoxI1, el BoxI2] = is (arr Node)
#guard alone [lit, el IntBox, el (Box int)] = is (arr (Box int))
-- var a = [preload("b.tscn"), preload("n.tscn")]
#guard alone [lit, el (scene Button), el (scene Node2D)] = is (arr (scene Node))
#guard alone [lit, el (scene Button), el Res] = is (arr Res)
-- var a = [$Button, null]: for the host `Button?` is the same reference
#guard alone [lit, el Button, .put .elem .null] = is (arr (opt Button))
#guard alone [lit, .put .elem .null, el Button, el Node2D] = is (arr (opt Node))
#guard alone [lit, el (opt Button), el (opt Node2D)] = is (arr (opt Node))
#guard alone [lit, el Node, el (opt Button)] = is (arr (opt Node))
#guard alone [lit, el (scene Button), .put .elem .null] = is (arr (opt (scene Button)))
-- `null` beside any other value, or alone
#guard alone [lit, el int, .put .elem .null] = is bareArr
#guard alone [lit, el (arr int), .put .elem .null] = is bareArr
#guard alone [lit, .put .elem .null] = is bareArr
-- Types that a container shared with the host cannot hold, and no type.
#guard alone [lit, el (opt int)] = is bareArr
#guard alone [lit, el (Pair int int)] = is bareArr
#guard alone [lit, el var] = is bareArr
#guard alone [lit, el int, .put .elem .unknown] = is bareArr
-- var a = [ints, more_ints], and [ints, floats]: each is an array
#guard alone [lit, el (arr int), el (arr int)] = is (arr (arr int))
#guard alone [lit, el (arr int), el (arr flt)] = is (arr bareArr)
#guard alone [lit, el (arr int), el bareArr] = is (arr bareArr)
#guard alone [lit, el (arr int), el (.dict str int)] = is bareArr
-- 03:23, 06:18: an `Array[int?]`, which `names.map(func(n): return hp.get(n))`
-- gives, goes into no `Array` and into no array that the host can hold.
#guard alone [w (arr (opt int))] = is (arr (opt int))
#guard alone [w (arr (opt int)), w (arr (opt int))] = is (arr (opt int))
#guard alone [w (arr (opt int)), w (arr int)] = isVariant
#guard alone [w (arr (opt int)), w bareArr] = isVariant
#guard alone [w (arr (Pair int int)), w (arr int)] = isVariant
#guard alone [w (arr (opt Button)), w (arr int)] = is bareArr
#guard alone [w (.dict str (opt int)), w (.dict str int)] = isVariant
#guard alone [w (.dict var int), w (.dict str int)] = isVariant
#guard alone [w (.dict str int), w (.dict name int)] = is bareDict
#guard alone [lit, el (arr (opt int))] = is bareArr
#guard alone [lit, el (arr (opt int)), el (arr int)] = is bareArr
#guard alone [lit, el int, w (arr (opt int))] = isVariant
#guard alone [lit, el int, w (arr flt)] = is bareArr
-- Functions of two signatures, and signals, whose types have no spelling.
#guard alone [lit, el (fn [int]), el (fn [int])] = is (arr (fn [int]))
#guard alone [lit, el (fn [Node]), el (fn [Node2D])] = is (arr bareFn)
#guard alone [lit, el (sig [int]), el (sig [int])] = is (arr bareSig)
#guard alone [lit, el (fn [int]), el (sig [int])] = is bareArr
-- untyped(a)
#guard alone [lit, el int, .escapes] = is bareArr
-- takes_ints(a), for func takes_ints(x: Array[int])
#guard alone [lit, el int, .held (arr int)] = is (arr int)
#guard alone [lit, .held (arr int)] = is (arr int)
-- takes_nodes(a), a.append(button): one container has one type
#guard alone [lit, el Button, .held (arr Node)] = is (arr Node)
#guard alone [lit, el Node, .held (arr Button)] = is bareArr
#guard alone [lit, .held (arr Button), .held (arr Node2D)] = is bareArr
-- var a = [1]; a = 5, and a = null
#guard alone [lit, el int, w int] = isVariant
#guard alone [lit, el int, .put .whole .null] = isVariant
#guard alone [lit, el int, .put .whole .unknown] = isVariant
#guard alone [lit, el int, .fresh .dict] = isVariant
-- var a = []; a = ints, for ints: Array[int]
#guard alone [lit, w (arr int)] = is (arr int)
#guard alone [lit, el int, w (arr flt)] = is bareArr
#guard alone [lit, el int, w bareArr] = is bareArr

/-! ## One that starts as a dictionary -/

def dic (fs : List (Fact Slot)) : Option (List Choice) := alone (.fresh .dict :: fs)
abbrev key (t : Ty) : Fact Slot := .put .key (.of t)
abbrev value (t : Ty) : Fact Slot := .put .val (.of t)
-- var d = {"a": 1}
#guard dic [key str, value int] = is (.dict str int)
-- d[&"b"] = 2: the key would turn into a String
#guard dic [key str, key name, value int] = is bareDict
#guard dic [key str, value Button, .put .val .null] = is (.dict str (opt Button))
#guard dic [key str] = is bareDict
#guard dic [key var, value int] = is bareDict
#guard dic [key str, value var] = is bareDict
#guard dic [key bareArr, value int] = is bareDict
-- `x[0] = 2` on a parameter tells for an array and for a dictionary.
#guard dic [key int, value str, el str] = is (.dict int str)
#guard alone [lit, key int, value str, el str] = is (arr str)

/-! ## Any other place: a parameter, a result, a variable -/

-- func f(x), with f(button), f(node2d)
#guard alone [w Button, w Node2D] = is Node
#guard alone [w int, w int] = is int
#guard alone [w int, w flt] = isVariant
#guard alone [w str, w name] = isVariant
-- f(node), f(node_or_null), f(null)
#guard alone [w Node, w (opt Button)] = is (opt Node)
#guard alone [w Button, .put .whole .null] = is (opt Button)
#guard alone [w int, .put .whole .null] = isVariant
#guard alone [w (opt int), .put .whole .null] = is (opt int)
#guard alone [.put .whole .null] = isVariant
-- Never called, called by name, handed on
#guard alone [] = isVariant
#guard alone [w Button, .put .whole .unknown] = isVariant
#guard alone [w Button, .escapes, .held Node] = is Button
-- What the host cannot hold is a type all the same.
#guard alone [w (Pair int int)] = is (Pair int int)
-- func wait(sig): await sig
#guard alone [w (sig [int])] = is bareSig
#guard alone [w (sig [int]), w (sig [str])] = is bareSig
#guard alone [w (sig []), w bareSig] = is bareSig
#guard alone [w (sig [.task int])] = isVariant
#guard alone [w (sig []), .put .whole .null] = isVariant
#guard alone [w (sig []), w int] = isVariant
#guard alone [w var] = isVariant
#guard alone [w (arr int), w (arr str)] = is bareArr
#guard alone [w (arr int), w (.dict int int)] = isVariant
-- func do(callback): callback.call()
#guard alone [w (fn [int]), w (fn [int])] = is (fn [int])
#guard alone [w (fn [Node]), w (fn [Node2D])] = is bareFn
#guard alone [w (fn [int]), w (fn []), w (fn [int])] = is bareFn
#guard alone [w bareFn, w (fn [int])] = is bareFn
-- The host holds no coroutine, and no function that takes what it cannot hold.
#guard alone [w (fnAsync [] int), w (fnAsync [] int)] = is (fnAsync [] int)
#guard alone [w (fnAsync [] int), w (fn [] int)] = isVariant
#guard alone [w (fn [.task int]), w (fn [int])] = isVariant
#guard alone [w (fn [sig [int]])] = isVariant
#guard alone [w (fn [int]), w int] = isVariant
#guard alone [w (fn [int]), w (sig [int])] = isVariant
#guard alone [w (fn [int]), .put .whole .null] = isVariant
-- var b = floats.slice(1); b.append(1): the 1 would turn into 1.0
#guard alone [w (arr flt), el flt] = is (arr flt)
#guard alone [w (arr flt), el int] = is bareArr
#guard alone [w (arr flt), .put .elem .unknown] = is bareArr

/-! ## Several slots -/

-- var a = [1]; var b = a; b.append(2)
#guard solved 2 [(0, lit), (0, el int), (1, .flow 0), (1, el int)] =
  some [.typed (arr int), .typed (arr int)]
-- the same, and untyped(b)
#guard solved 2 [(0, lit), (0, el int), (1, .flow 0), (1, .escapes)] =
  some [.typed bareArr, .typed bareArr]
#guard solved 2 [(0, lit), (0, el Button), (1, .flow 0), (1, el Node2D)] =
  some [.typed (arr Node), .typed (arr Node)]
-- var a = [1]; var b = []: slots without a flow do not touch
#guard solved 2 [(0, lit), (0, el int), (1, lit)] = some [.typed (arr int), .typed bareArr]
-- func log(x); log(node); log(ints), for var node = $Button, var ints = [1].
-- `x` is a Variant, so `ints` goes where anything may be put in. `node` keeps
-- its type.
#guard solved 3 [(0, .flow 1), (0, .flow 2), (1, w Button), (2, lit), (2, el int)] =
  some [.variant, .typed Button, .typed bareArr]
-- log(ints); log(strs): `x` is an array, of no one type
#guard solved 3 [(0, .flow 1), (0, .flow 2), (1, lit), (1, el str), (2, lit), (2, el int)] =
  some [.typed bareArr, .typed bareArr, .typed bareArr]
-- func add(x): list.append(x), and x.hp for an Enemy: the choices follow each
-- other through a chain, and up through an override (0 is the base's `x`)
#guard solved 3 [(0, w Button), (1, .flow 0), (1, w Node2D), (2, .flow 1)] =
  some [.typed Button, .typed Node, .typed Node]
#guard solved 2 [(0, w Button), (0, .put .whole .unknown), (1, .flow 0)] = some [.variant, .variant]
#guard solved 2 [(0, .flow 1), (1, .flow 0)] = some [.variant, .variant]
#guard solved 2 [(0, .flow 1), (1, .flow 0), (1, w int)] = some [.typed int, .typed int]
-- signal died(who); died.emit(button); died.emit(node2d); died.connect(on_died),
-- for func on_died(x)
#guard solved 2 [(0, w Button), (0, w Node2D), (1, .flow 0)] = some [.typed Node, .typed Node]
-- the same, and emit_signal("died", v) for a `v` of no type
#guard solved 2 [(0, w Button), (0, .put .whole .unknown), (1, .flow 0)] =
  some [.variant, .variant]

/-! ## Single rounds, whose facts depend on the choices -/

-- var a = []; var b = []; a.append(b[0]); b.append(1)
def first : Facts Unit := facts 2 [(0, lit), (0, .put .elem .open_), (1, lit), (1, el int)]
#guard round G first (fresh first) = some #[.undecided, .typed (arr int)]
def second : Facts Unit := facts 2 [(0, lit), (0, el int), (1, lit), (1, el int)]
#guard round G second #[.undecided, .typed (arr int)] = some #[.typed (arr int), .typed (arr int)]
#guard round G second #[.typed (arr int), .typed (arr int)] = none
-- `first` again without `b`'s type reaching `a`: nothing changes any more, so
-- the slot that waits falls.
#guard round G first #[.undecided, .typed (arr int)] = some #[.typed bareArr, .typed (arr int)]
-- var inner = [button]; var outer = [inner]; inner.append(node2d), where the
-- last is known a round later. `outer` follows `inner`.
def nest (i : Ty) (o : Option Ty) (more : List (Slot × Fact Slot)) : Facts Unit :=
  facts 2 ([(0, lit), (0, el Button), (1, lit), (1, el i)] ++ o.toList.map (0, .held ·) ++ more)
#guard round G (facts 2 [(0, lit), (0, el Button), (0, .put .elem .open_), (1, lit),
    (1, .put .elem .open_)]) #[.undecided, .undecided] = some #[.typed (arr Button), .undecided]
#guard round G (nest (arr Button) none [(0, .put .elem .open_)])
  #[.typed (arr Button), .undecided] = some #[.typed (arr Button), .typed (arr (arr Button))]
#guard round G (nest (arr Button) (some (arr Button)) [(0, el Node2D)])
  #[.typed (arr Button), .typed (arr (arr Button))] =
  some #[.typed (arr Node), .typed (arr (arr Button))]
#guard round G (nest (arr Node) (some (arr Button)) [(0, el Node2D)])
  #[.typed (arr Node), .typed (arr (arr Button))] =
  some #[.typed (arr Node), .typed (arr (arr Node))]
#guard round G (nest (arr Node) (some (arr Node)) [(0, el Node2D)])
  #[.typed (arr Node), .typed (arr (arr Node))] = none
-- var f = func(x): ..., where the type of `x` is a slot of its own
#guard round G (facts 1 [(0, w (fn [Node]))]) #[.typed (fn [Button])] = some #[.typed (fn [Node])]
#guard round G (facts 1 [(0, w (fn [Node])), (0, w (fn []))]) #[.typed (fn [Node])] = some #[.typed bareFn]
#guard round G (facts 1 [(0, w (fn [Node])), (0, w (fn []))]) #[.typed bareFn] = none
#guard round G (facts 1 [(0, w (fn [Node]))]) #[.typed bareFn] = some #[.variant]
-- A choice only moves up. What the facts ask for now has to follow from it.
#guard round G (facts 1 [(0, lit), (0, el Button)]) #[.typed (arr Node)] = some #[.typed bareArr]
#guard round G (facts 1 [(0, w Button)]) #[.typed Node] = some #[.variant]
#guard round G (facts 1 [(0, w Button), (0, .put .whole .null)]) #[.typed Button] =
  some #[.typed (opt Button)]
#guard round G (facts 1 [(0, lit), (0, .put .elem .open_)]) #[.typed (arr int)] =
  some #[.typed bareArr]
#guard round G (facts 1 [(0, lit), (0, el int)]) #[.typed bareArr] = none
#guard round G (facts 1 [(0, w int)]) #[.variant] = none

/-! ## A whole script

`turret.gd` in SpecAudit/Migrate.lean, while the type of `who` in
`seen.append(who)` is `v`. The slots are `target`, `seen`, the loop variable `b`,
the parameter `who`, `before`, the result of `aim`, and `old`. -/

def turret (v : Value) : List (Slot × Fact Slot) :=
  [(0, .put .whole .null), (1, lit), (2, w Control), (3, .flow 2), (3, w Node2D), (6, .flow 5),
    (6, .held Node), (4, .flow 0), (0, .flow 3), (1, .put .elem v), (5, .flow 4)]

-- The first round knows `b`, and of `who` only what does not come from a slot.
#guard round G (facts 7 (turret .open_)) (fresh (facts 7 (turret .open_))) =
  some #[.undecided, .undecided, .typed Control, .typed Node2D, .undecided, .undecided, .undecided]
-- `var target: Node?`, `var seen: Array[Node]`, `b: Control`, `who: Node`
#guard solved 7 (turret (.of Node)) =
  some [.typed (opt Node), .typed (arr Node), .typed Control, .typed Node, .typed (opt Node),
    .typed (opt Node), .typed (opt Node)]

/-! 100000 slots in one chain of assignments, and 100000 values in one slot. Time
that grows with the square of either does not finish within the limit. -/

def chain : Facts Unit :=
  ⟨100000, (((Array.range 99999).map fun s => ⟨s + 1, .flow s, ()⟩).push ⟨0, lit, ()⟩).push
    ⟨0, el int, ()⟩⟩
#guard round G chain (fresh chain) = some (Array.replicate 100000 (.typed (arr int)))
def many : Facts Unit :=
  ⟨1, ((Array.range 100000).map fun i => ⟨0, el (if i % 2 = 0 then Button else Node2D), ()⟩).push
    ⟨0, lit, ()⟩⟩
#guard round G many #[.undecided] = some #[.typed (arr Node)]

#eval CheckTotal.assertCleanClosure [``Migrate.round] [`Types, `Migrate]

end SpecAudit.Dec
