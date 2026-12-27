module

public import Front.Check.Cx

public section

/-
Which code gets to the slot behind a property itself (§2.2 point 4).

The name of a property with an accessor stands for a call. In the code that is this accessor it stands for the slot, or the
accessor would call itself for ever. So it depends on whose code it is, and on nothing that runs.
-/

namespace Check
open Types Out
open Front (BodyId Decl)

/-- Only the declaring class itself can qualify a direct access to a static backing slot. -/
def backingClass : Thing → Option DeclId
  | .type (.type (.cls (.script k) _)) | .type (.decl k _) => some k
  | _ => none

section
variable {σ : Type}

/-- The function `f` is one that the variable `x` names behind `get =` or `set =`. -/
def namesAccessor (x f : Decl) : Bool :=
  let is (a : Option Front.Accessor) : Bool := match a, f.name with
    | some (.named n), some m => n == m
    | _, _ => false
  f.kind == .func && x.static == f.static && (is x.getter || is x.setter)

/-- The body `b` is code of an accessor of the variable `d`: one that is written out with it, or a function of the name that
`d` gives, with the defaults of its parameters. An override in a class below is one too. The function of a class above that
of `d` is none: it was there before `d`. A lambda in such code is not part of it. -/
def accessorFor (b : BodyId) (d : DeclId) : J σ Bool := do
  match b.role with
  | .getter | .setter => return b.owner == d
  | .func | .default _ =>
    let (some x, some f) := (← decl? d, ← decl? b.owner) | return false
    if !namesAccessor x f then return false
    let (some c, some k) := (x.parent, f.parent) | return false
    climb (fun a => pure (a == c)) (← walkBound) k
  | .init | .annotation _ => return false

end

/-- Direct storage access is available only from this field's own accessor.
The receiver of a bare name and of a name directly behind `self` is implicit. -/
def usesBacking (c : Cx) (owner d : DeclId) (e : Decl) (on : Option UInt32) : Judge St Bool := do
  if c.inside.lambda || (e.getter.isNone && e.setter.isNone) then return false
  let .body b := c.site.piece | return false
  if let some n := on then
    let near ← Judge.look fun (s : St) =>
      let x := s.slot n
      .ok (if e.static then x.thing.toOption.bind backingClass == some owner
           else x.found matches .ok (some { source := .self, .. }))
    if !near then return false
  accessorFor b d

/-- What reads and writes of an object field do, including named assignments at construction. -/
def objectSlot (field : Front.Check.Program.ScriptField) (iface : Bool) : Front.Check.Program.Slot :=
  if iface then .asked field.owner field.decl else .member field

/-- A compound update or a write through a part also needs the old value. -/
def St.slotReads (s : St) : List DeclId :=
  (s.slots.toList.filterMap fun x => x.found.toOption.join.bind (·.backingRead)).eraseDups

end Check
