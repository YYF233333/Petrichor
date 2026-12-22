import Types

/-
A small project to check the relations on. It has a legal shape, so the
premise of the theorems can be met, and it holds the declarations that the
reviews of f66c613d used in their counterexamples.
-/

namespace SpecAudit
open Types

/-! Names, engine classes 0 to 8. -/

abbrev int : Ty := .builtin .int
abbrev flt : Ty := .builtin .float
abbrev str : Ty := .builtin .string
def eng (n : NameId) : Ty := .cls (.engine n) []
def did (n : UInt32) : DeclId := ⟨1, n⟩
def scr (n : UInt32) : Ty := .cls (.script (did n)) []
def pOf (d : DeclId) (i : Nat) : Ty := .param ⟨d, i⟩
/-- A type parameter of a declaration without constraints. -/
def par (d : DeclId) (i : Nat) : TypeParam := { id := ⟨d, i⟩ }

abbrev Obj := eng 0
abbrev Node := eng 4
abbrev Node2D := eng 5
abbrev Control := eng 6
abbrev Button := eng 7
/-- `class MyCtrl extends Control` with `const MODE` and `var text: int`. -/
abbrev MyCtrl := scr 10
/-- `class S extends Node`. -/
abbrev S := scr 11
/-- `class A extends Node implements I`, and `B` likewise. -/
abbrev A := scr 12
abbrev B := scr 13
abbrev I : Ty := .iface (did 20) []
/-- `class Cell[T]` with `func f[U](x: T, other: Cell[U]) -> bool`. -/
def Cell (t : Ty) : Ty := .cls (.script (did 14)) [t]
/-- `interface AnyCell: func f[U](x: U, other: Cell[U]) -> bool`. -/
abbrev AnyCell : Ty := .iface (did 21) []
/-- `interface MakesOwn: func f[U: Node]() -> U`. -/
abbrev MakesOwn : Ty := .iface (did 22) []
/-- `interface MakesRes: func f[U: Node]() -> Resource`. -/
abbrev MakesRes : Ty := .iface (did 23) []
/-- `struct Loop: var next: Loop = f()`. -/
abbrev Loop : Ty := .struct_ (did 30) []
/-- `struct Pair[X, Y]: var first: X; var second: Y`. -/
def Pair (s t : Ty) : Ty := .struct_ (did 31) [s, t]
/-- `enum Chain[X] { End, Link(x: X, tail: Chain[X]) }`. -/
def Chain (t : Ty) : Ty := .enum_ (.script (did 40)) [t]
/-- `enum Grow[X] { End, Link(x: X, tail: Grow[Task[X]]) }` (03:312). -/
def Grow (t : Ty) : Ty := .enum_ (.script (did 41)) [t]
/-- `enum Dir { UP = 1, DOWN }`. -/
abbrev Dir : Ty := .enum_ (.script (did 42)) []
/-- The engine's `Error`, which it declares; number 919 it does not. -/
abbrev Err : Ty := .enum_ (.engine none 90) []
abbrev Ghost : Ty := .enum_ (.engine none 919) []

def classes : ClassRef → Option ClassEntry
  | .engine 0 => some { base := none, depth := 0 }
  | .engine 1 => some { base := some ⟨.engine 0, []⟩, depth := 1 }
  | .engine 2 => some { base := some ⟨.engine 1, []⟩, depth := 2 }
  | .engine 3 => some { base := some ⟨.engine 2, []⟩, depth := 3 }
  | .engine 4 => some { base := some ⟨.engine 0, []⟩, depth := 1 }
  | .engine 5 => some { base := some ⟨.engine 4, []⟩, depth := 2 }
  | .engine 6 => some { base := some ⟨.engine 4, []⟩, depth := 2 }
  | .engine 7 => some { base := some ⟨.engine 6, []⟩, depth := 3 }
  | .script ⟨1, 10⟩ => some { base := some ⟨.engine 6, []⟩, depth := 3 }
  | .script ⟨1, 11⟩ => some { base := some ⟨.engine 4, []⟩, depth := 2 }
  | .script ⟨1, 12⟩ => some { base := some ⟨.engine 4, []⟩, implements := [⟨did 20, []⟩], depth := 2 }
  | .script ⟨1, 13⟩ => some { base := some ⟨.engine 4, []⟩, implements := [⟨did 20, []⟩], depth := 2 }
  | .script ⟨1, 14⟩ => some { typeParams := [par (did 14) 0], base := some ⟨.engine 1, []⟩, depth := 2 }
  | _ => none

/-- A public method with one type parameter, which the declaration `d` has. -/
def generic1 (d : DeclId) (uppers : List Upper) (ps : List Ty) (t : Ty) : Member :=
  ⟨true, .method ⟨[⟨⟨d, 0⟩, ⟨uppers, []⟩⟩], ⟨false, ps, [], none, t⟩⟩ false⟩

def linkOf (d : DeclId) (tail : Ty) : EnumEntry where
  typeParams := [par d 0]
  cases := .payload [(1, []), (2, [(3, pOf d 0), (4, tail)])]

/-- `MODE` is name 50 and `text` 51. `Button` has a constant and a property of
these names too, and its `text` is a `String`. The method `f` is 52. -/
def H : Hier where
  objectId := 0
  refCountedId := 1
  resourceId := 2
  packedSceneId := 3
  nodeId := 4
  conversionErrorId := did 1
  cancelReasonId := did 2
  positional n := 1000 + n.toUInt32
  cls? := classes
  iface? := fun
    | ⟨1, 20⟩ | ⟨1, 21⟩ | ⟨1, 22⟩ | ⟨1, 23⟩ => some { depth := 0 }
    | _ => none
  struct? := fun
    | ⟨1, 1⟩ => some ⟨[], [⟨60, false⟩]⟩
    | ⟨1, 30⟩ => some ⟨[], [⟨61, true⟩]⟩
    | ⟨1, 31⟩ => some ⟨[par (did 31) 0, par (did 31) 1], [⟨62, false⟩, ⟨63, false⟩]⟩
    | _ => none
  enum? := fun
    | ⟨1, 2⟩ => some ⟨[], .plain [70, 71, 72]⟩
    | ⟨1, 40⟩ => some (linkOf (did 40) (Chain (pOf (did 40) 0)))
    | ⟨1, 41⟩ => some (linkOf (did 41) (Grow (.task (pOf (did 41) 0))))
    | ⟨1, 42⟩ => some ⟨[], .plain [73, 74]⟩
    | _ => none
  engineEnum? := fun | none, 90 => some ⟨true⟩ | _, _ => none
  fieldTy? := fun
    | ⟨1, 1⟩, 60 => some str
    | ⟨1, 30⟩, 61 => some Loop
    | ⟨1, 31⟩, 62 => some (pOf (did 31) 0)
    | ⟨1, 31⟩, 63 => some (pOf (did 31) 1)
    | _, _ => none
  caseNumber? := fun
    | ⟨1, 2⟩, 70 => some 0
    | ⟨1, 2⟩, 71 => some 1
    | ⟨1, 2⟩, 72 => some 2
    | ⟨1, 42⟩, 73 => some 1
    | ⟨1, 42⟩, 74 => some 2
    | _, _ => none
  memberNames := fun
    | .cls (.engine 7) | .cls (.script ⟨1, 10⟩) => [50, 51]
    | .cls (.script ⟨1, 14⟩) | .iface ⟨1, 21⟩ | .iface ⟨1, 22⟩ | .iface ⟨1, 23⟩ => [52]
    | _ => []
  member? := fun
    | .cls (.script ⟨1, 14⟩), 52 =>
      some (generic1 (did 80) [] [pOf (did 14) 0, Cell (pOf (did 80) 0)] (.builtin .bool))
    | .iface ⟨1, 21⟩, 52 =>
      some (generic1 (did 81) [] [pOf (did 81) 0, Cell (pOf (did 81) 0)] (.builtin .bool))
    | .iface ⟨1, 22⟩, 52 => some (generic1 (did 82) [.cls ⟨.engine 4, []⟩] [] (pOf (did 82) 0))
    | .iface ⟨1, 23⟩, 52 => some (generic1 (did 83) [.cls ⟨.engine 4, []⟩] [] (eng 2))
    | _, 50 => some ⟨true, .other⟩
    | .cls (.engine _), 51 => some ⟨true, .prop str (some str)⟩
    | _, 51 => some ⟨true, .prop int (some int)⟩
    | _, _ => none
  declCount _ := 8

end SpecAudit
