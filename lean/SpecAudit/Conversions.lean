import Types.Dec.Conv
import Basis.Engine

/-
03 §3.1.1 items 1 and 2, worked out for each two of the engine's own types and for enums: what an assignment takes is what Godot takes
and loses nothing by, but for the exceptions that somebody chose.

`Basis.table_derived` proves this of the relation `Types.Widens`. This asks the function that the rules run, and imports no proof about
either: a mistake that breaks the proof keeps all that imports it from being built, and this is built all the same.
-/

namespace SpecAudit.Conversions
open Types Basis

/-- Of the choices `Basis.rounds` and `Basis.tidies`: taken, though two values can become one. -/
def lossy : List Pair :=
  [(.int, .float), (.vector2i, .vector2), (.vector3i, .vector3), (.vector4i, .vector4), (.rect2i, .rect2), (.string, .nodePath), (.nodePath, .string)]

/-- Of the choice `Basis.truthsApart`: refused, though Godot takes it and nothing is lost. -/
def apart : List Pair := [(.bool, .int), (.bool, .float)]

/-- `Basis.Takes`, `Basis.Loses` and `Basis.Copies` hold these lists against the answers in godot-4.8.json. -/
def expected (p : Pair) : Bool :=
  takesAnswer p == "compiles" && !apart.contains p && (lossy.contains p || !(losses.any (·.types == p) || renewals.any (·.1 == p)))

/-- One enum with numbers and one with fields of the project's own, and one of the engine. -/
def H : Hier where
  objectId := 0
  refCountedId := 1
  resourceId := 2
  packedSceneId := 3
  nodeId := 4
  conversionErrorId := ⟨1, 1⟩
  cancelReasonId := ⟨1, 2⟩
  positional n := 1000 + n.toUInt32
  cls? _ := none
  iface? _ := none
  struct? _ := none
  enum? := fun
    | ⟨1, 10⟩ | ⟨1, 11⟩ => some ⟨[], .plain [20, 21]⟩
    | ⟨1, 12⟩ => some ⟨[], .payload [(20, []), (21, [(30, .builtin .int)])]⟩
    | _ => none
  engineEnum? := fun | none, 40 => some default | _, _ => none
  fieldTy? _ _ := none
  caseNumber? := fun
    | ⟨1, 10⟩, 20 | ⟨1, 11⟩, 20 => some 0
    | ⟨1, 10⟩, 21 | ⟨1, 11⟩, 21 => some 1
    | _, _ => none
  memberNames _ := []
  member? _ _ := none
  declCount _ := 3

def own : Ty := .enum_ (.script ⟨1, 10⟩) []
def other : Ty := .enum_ (.script ⟨1, 11⟩) []
def fields : Ty := .enum_ (.script ⟨1, 12⟩) []
def engine : Ty := .enum_ (.engine none 40) []

def takes (s t : Ty) : Option ConvKind := conv H [] {} s t

/-- The pairs for which the function says something else. -/
def differ : List Pair :=
  pairs.filter fun p => takes (.builtin p.1) (.builtin p.2) != if p.1 == p.2 then some .same else if expected p then some .widen else none

#guard differ == []
-- So many are asked for, and so many of two different types are taken: the twelve of items 2a, 2c and 2d.
#guard pairs.length == 37 * 37
#guard (pairs.filter fun p => p.1 != p.2 && (takes (.builtin p.1) (.builtin p.2)).isSome) ==
  [(.int, .float), (.string, .stringName), (.string, .nodePath), (.stringName, .string), (.nodePath, .string), (.vector2i, .vector2),
   (.vector3i, .vector3), (.vector4i, .vector4), (.rect2i, .rect2), (.transform2D, .transform3D), (.transform3D, .projection), (.basis, .transform3D)]

-- Item 2b: an enum with numbers goes where its number goes.
#guard [own, engine].all fun e => builtins.all fun t => takes e (.builtin t) == if t == .int || expected (.int, t) then some .widen else none
-- And nothing becomes an enum by itself, which Godot takes of an `int` (`Basis.Godot.NumberToEnum`).
#guard [own, engine, fields].all fun e => builtins.all fun s => (takes (.builtin s) e).isNone
-- One with fields has no number, and no enum is another.
#guard builtins.all fun t => (takes fields (.builtin t)).isNone
#guard [own, other, fields, engine].all fun s => [own, other, fields, engine].all fun t => takes s t == if s == t then some .same else none

end SpecAudit.Conversions
