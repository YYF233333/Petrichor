module

public import CoreK.Parts
public import Front.Check.Program.Contract

public section

/-
Whether the rows of a program say of each class what its declarations say.

`CoreK.check` finds every row for a slot well typed, and that no class with objects leaves one
open. It cannot see that a row names another method than the source means: of two methods with one
signature, or that of a base class where the class has overridden it since. So the rows are held
to the declarations here. What answers is worked out by the rule itself (§2.6.3): the nearest
method of the name from the class on upwards. Only the choice to convert a task's result comes
from `Class.fills`. It can outlive the difference in types which called for it, as when a method
returns `T: Node` for a slot returning `Node`, and one call chooses `T = Node`.

A property that an interface asks for has two slots, and an entry in each that gets to the variable
or the engine's property which serves. The types do not say which: two variables of a class can have
the same one. So the entry is held to the very storage, or to the engine's method.
-/

namespace Front.Verify
open Front.Check.Program
open Types

/-- The entries that `e` calls directly or starts as tasks. -/
def enters (p : CoreK.Program) (e : CoreK.Entry) : List String :=
  e.blocks.toList.filterMap fun b => match b.edge with
    | .call (.op o) .. => some o.name
    | .ask o .. => if o.name.startsWith "task.start." then (p.requests[o.ref.toNat]?).bind (·.enters) else none
    | _ => none

/-- The entries that `e` enters, and the slots by which it enters one. -/
def goes (e : CoreK.Entry) : List String :=
  e.blocks.toList.filterMap fun b => match b.edge with
    | .call (.op o) .. | .call (.slot o) .. => some o.name
    | _ => none

/-- What `e` can enter by a direct call before it has set the class `cls` up. -/
def early (p : CoreK.Program) (cls : String) (e : CoreK.Entry) : List String :=
  let next (b : CoreK.Block) : List CoreK.BlockId := match b.edge with
    | .ask o _ _ arms =>
      let sets := o.name == "rt.ensure_class" && o.args.toList.map (p.types[·.toNat]?) == [some (.named cls #[])]
      ((arms.filter fun a => !(sets && a.tag == "ready")).map (·.target.block)).toList
    | x => (x.targets.map (·.block)).toList
  let step (seen : List CoreK.BlockId) : List CoreK.BlockId :=
    (seen ++ seen.flatMap fun i => (e.blocks[i.toNat]?.map next).getD []).eraseDups
  let reached := e.blocks.foldl (fun seen _ => step seen) [0]
  enters p { e with blocks := (reached.filterMap (e.blocks[·.toNat]?)).toArray }

/-- What the code of an entry gets to outside of itself: the storage of variables that it reads and that it writes, and the
requests to the engine with their operands. -/
structure Reach where
  reads  : List String
  writes : List String
  engine : List (String × List CoreK.Atom)
  deriving BEq

def reach (e : CoreK.Entry) : Reach :=
  let ofObjects (n : String) : Bool := n.startsWith "member." || n.startsWith "static."
  let steps := e.blocks.toList.flatMap (·.stmts.toList)
  { reads := (steps.filterMap fun | .load _ _ o _ => some o.name | _ => none).filter ofObjects
    writes := (steps.filterMap fun | .swap _ _ o .. => some o.name | _ => none).filter ofObjects
    engine := e.blocks.toList.filterMap fun b => match b.edge with
      | .ask o xs .. => if o.name.startsWith "engine." then some (o.name, xs.toList) else none
      | _ => none }

/-- Whether `e` gets to nothing but the entry or slot `name`, and to that once. -/
def onlyGoes (e : CoreK.Entry) (name : String) : Bool := goes e == [name] && reach e == ⟨[], [], []⟩

/-- The accessor that the source gives the variable `m` of `c` for the read, or with `writes` for the write, has an entry (§2.2
point 4). For `get = g` that comes to the nearest `g` from `c` upwards: by its slot, as a class below can have another, and to
the function itself where it is static. If no script has a `g`, it is a method of the engine. Which row that is, the library
says, so here it is only sure that no code and no variable of a script stands in for it. -/
def Classes.through (cs : Classes) (c : Class) (m : Check.Program.Member) (writes : Bool) (p : CoreK.Program) : Except String Unit := do
  let text (k : Class) (what : Of) : String := (Sym.of k.name what).text
  let some a := if writes then m.setter else m.getter | return
  let entry := text c (.code (if writes then .set m.name else .get m.name))
  let some e := p.entries.find? (·.name == entry) | throw s!"{entry} has no code"
  let .func f := a | return
  match cs.nearest? c f with
  | some (k, g) =>
    let runs := if g.kind == .static then text k (.code (.func f)) else text k (.slot (.call f))
    unless onlyGoes e runs do throw s!"{entry} calls {goes e}, and {runs} is there for it"
  | none => unless (goes e).isEmpty && { reach e with engine := [] } == ⟨[], [], []⟩ do throw s!"{entry} calls {goes e}, and no script has {f}"

/-- The slot of the property `a` of the interface `i` for the read, or with `writes` for the write, comes in the objects of
`c` to what serves there: the variable of that name, by its accessor if it has one for that, or else the property of the
engine. -/
def Classes.serves (cs : Classes) (c i : Class) (a : Asked) (writes : Bool) (p : CoreK.Program) : Except String Unit := do
  let text (k : Class) (what : Of) : String := (Sym.of k.name what).text
  let cls := text c .self
  let slot : SlotName := if writes then .set a.name else .get a.name
  let key := text i (.slot slot)
  let some entry := p.dispatchTo cls key
    | if c.isAbstract && (cs.variable? c a.name).isNone then return
      throw s!"{key} of {cls} is open"
  let some k := (cs.line c).find? fun k => entry == text k (.impl i.name slot)
    | throw s!"{key} of {cls} is {entry}, which is no entry for it"
  let some e := p.entries.find? (·.name == entry) | throw s!"{key} of {cls} is {entry}, which has no code"
  if let some (o, m) := cs.variable? c a.name then
    if (if writes then m.setter else m.getter).isSome then
      let runs := text o (.code (if writes then .set m.name else .get m.name))
      unless onlyGoes e runs do throw s!"{entry} calls {goes e}, and {runs} is there for {key} of {cls}"
      return
  unless (goes e).isEmpty do throw s!"{entry} calls {goes e}, and nothing has to run for {key} of {cls}"
  let is := reach e
  match cs.variable? c a.name with
  | some (o, m) =>
    let row := text o (.member m.name)
    let wants : Reach := if writes then { reads := [], writes := [row], engine := [] } else { reads := [row], writes := [], engine := [] }
    unless is == wants do throw s!"{entry} gets to {is.reads ++ is.writes ++ is.engine.map (·.1)}, and {row} is there for {key} of {cls}"
  | none =>
    let some { by_ := .prop x, rows := (get, set), .. } := k.serves.find? (·.asked == a.decl)
      | throw s!"{key} of {cls} is {entry}, and nothing is there for it"
    let row := if writes then set else get
    let fits : Bool := match is.engine with
      | [(n, _ :: more)] => n == row && (x.index.toList.map fun i => CoreK.Atom.lit (.int i.toInt64)).isPrefixOf more
      | _ => false
    if !fits && is.engine.map (·.1) == [row] then throw s!"{entry} gives {row} other operands than {key} of {cls} needs"
    unless fits && is.reads.isEmpty && is.writes.isEmpty do
      throw s!"{entry} gets to {is.reads ++ is.writes ++ is.engine.map (·.1)}, and {row} is there for {key} of {cls}"

/-- Each slot that the objects of `c` answer for comes to the method that is meant, and each variable that they have to have full
is one of theirs, in the closed program `p`. -/
def Classes.answers (cs : Classes) (c : Class) (p : CoreK.Program) : Except String Unit := do
  let text (k : Class) (what : Of) : String := (Sym.of k.name what).text
  let cls := text c .self
  let some d := p.decls.find? (·.name == cls) | throw s!"{cls} has no declaration"
  unless d.form == (if c.isIface then CoreK.DeclForm.interface else if c.isAbstract then .abstract else .concrete) do
    throw s!"{cls} is declared in another way"
  if c.isIface then return
  unless d.required.isEmpty do
    let line := p.chain cls
    for { name, .. } in d.required do
      let owner := join (name.splitOn ".").dropLast
      unless line.any (fun k => owner == s!"member.{k}") && p.storages.any (·.name == name) do
        throw s!"{cls} requires {name}, which is no variable of it or of a class above it"
  for (asked, f) in (cs.asked c).flatMap fun (k, f) => (cs.forms f).map (k, ·) do
    -- An override has the type arguments of the call, and so the mark.
    let key := text asked (.slot (.call f.name)) ++ f.mark
    let found := p.dispatchTo cls key
    match (cs.nearest? c f.name).filter (·.2.body), found with
    | none, none => unless c.isAbstract do throw s!"{cls} leaves {key} open, and is not abstract"
    | none, some entry => throw s!"{key} of {cls} is {entry}, and the class has no such method"
    | some (k, g), none => throw s!"{key} of {cls} is open, and {text k (.code (.func g.name))} answers for it"
    | some (k, g), some entry =>
      let runs := text k (.code (.func g.name)) ++ f.mark
      if entry != runs then
        -- An entry that converts, or sets a class up, and calls it. The class that has it finds the same method. That of a static
        -- function for its own slot is in the slots above too, if the signatures are the same.
        let own := (k :: cs.line c).find? fun e =>
          entry == text e (.impl (if g.kind == .static && e.decl == k.decl && entry == text k (.impl k.name (.call g.name)) ++ f.mark
            then k.name else asked.name) (.call f.name)) ++ f.mark
        unless own.any fun e => (cs.nearest? e f.name).any (·.2.decl == g.decl) do
          throw s!"{key} of {cls} is {entry}, and {runs} answers for it"
        let some e := p.entries.find? (·.name == entry) | throw s!"{key} of {cls} is {entry}, which has no code"
        let calls := enters p e
        let result := g.ret.subst (g.typeParams.zip f.typeArgs)
        let converts := g.async && own.any fun k => k.fills.any fun slot =>
          slot.asked == f.decl && (slot.adapt.bind (·.result)).isSome
        if g.async && result != f.ret && !converts then throw s!"{entry} does not convert the result for {key} of {cls}"
        let target := if converts then CoreK.taskBodyName runs (g.kind != .static) else runs
        unless !calls.isEmpty && calls.all (· == target) do throw s!"{entry} calls {calls}, and {runs} answers for {key} of {cls}"
        -- The object only chooses a static function. Its use is what sets up the class that declares it (§5.2.1).
        if g.kind == .static && !(early p (text k .self) e).isEmpty then
          throw s!"{entry} calls {runs} before {text k .self} is set up"
  for m in c.members ++ c.statics do
    Classes.through cs c m false p
    Classes.through cs c m true p
  for (i, a) in cs.demands c do
    Classes.serves cs c i a false p
    if a.writes then Classes.serves cs c i a true p

end Front.Verify
