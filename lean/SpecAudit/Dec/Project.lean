import SpecAudit.Project

/-
More declarations for the tables: members for tests between object types,
generic declarations, and declarations that repeat to measure speed. The
expectations in the tables are worked out by hand from docs/spec, never copied
from an implementation.
-/

namespace SpecAudit.Dec
open Types SpecAudit

abbrev bool : Ty := .builtin .bool
abbrev v2 : Ty := .builtin .vector2
abbrev v2i : Ty := .builtin .vector2i
abbrev name : Ty := .builtin .stringName
abbrev path : Ty := .builtin .nodePath
abbrev bareArr : Ty := .builtin .bareArray
abbrev bareFn : Ty := .builtin .bareCallable
abbrev bareSig : Ty := .builtin .bareSignal
abbrev var : Ty := .variant
abbrev opt (t : Ty) : Ty := .option t
abbrev arr (t : Ty) : Ty := .array t
abbrev scene (t : Ty) : Ty := .packedScene t
abbrev Res := eng 2
abbrev Scene := eng 3
def fn (ps : List Ty) (t : Ty := .void) : Ty := Ty.mkFunc false ps [] none t
def fnOpt (ps qs : List Ty) (r : Option Ty := none) (t : Ty := .void) : Ty := Ty.mkFunc false ps qs r t
def fnAsync (ps : List Ty) (t : Ty) : Ty := Ty.mkFunc true ps [] none t
abbrev sig (ps : List Ty) : Ty := .signal () ps

abbrev X : TypeParamId := ⟨did 99, 0⟩
abbrev tx : Ty := .param X
def with_ (caps : List Cap) (uppers : List Upper := []) : Env := [⟨X, ⟨uppers, caps⟩⟩]
def isNode : List Upper := [.cls ⟨.engine 4, []⟩]

def method (ps : List Ty) (t : Ty := .void) (pub := true) : Member :=
  ⟨pub, .method ⟨[], ⟨false, ps, [], none, t⟩⟩ false⟩
def methodOpt (qs : List Ty) (t : Ty := .void) : Member :=
  ⟨true, .method ⟨[], ⟨false, [], qs, none, t⟩⟩ false⟩
def prop (t : Ty) (write := true) (pub := true) : Member :=
  ⟨pub, .prop t (if write then some t else none)⟩

/-- Interfaces 200 to 216 and classes 220 to 224 for the tests of 03:42-46. -/
abbrev Itf (n : UInt32) : Ty := .iface (did n) []
def members : OwnerRef → List (NameId × Member)
  -- f() and f(x: int)
  | .iface ⟨1, 200⟩ => [(1, method [])]
  | .iface ⟨1, 201⟩ => [(1, method [int])]
  -- f(x: int) and f(x: String)
  | .iface ⟨1, 202⟩ => [(1, method [str])]
  -- f() -> int and f() -> float; f() -> Node2D and f() -> Control
  | .iface ⟨1, 203⟩ => [(1, method [] int)]
  | .iface ⟨1, 204⟩ => [(1, method [] flt)]
  -- var p: int, var p: float, @readonly var p: Node, @readonly var p: Node2D
  | .iface ⟨1, 205⟩ => [(2, prop int)]
  | .iface ⟨1, 206⟩ => [(2, prop flt)]
  | .iface ⟨1, 207⟩ => [(2, prop Node false)]
  | .iface ⟨1, 208⟩ => [(2, prop Node2D false)]
  | .iface ⟨1, 209⟩ => [(2, prop Control false)]
  -- signal p(x: int)
  | .iface ⟨1, 210⟩ => [(2, ⟨true, .signal [int]⟩)]
  -- a class with pub var p: int, one with a private one, one with an open
  -- method f(x: int), one whose engine method f() cannot be overridden
  | .cls (.script ⟨1, 220⟩) => [(2, prop int)]
  | .cls (.script ⟨1, 221⟩) => [(2, prop int true false)]
  | .cls (.script ⟨1, 222⟩) => [(1, method [int])]
  | .cls (.engine 40) => [(1, ⟨true, .method ⟨[], ⟨false, [], [], none, .void⟩⟩ true⟩)]
  | .iface ⟨1, 211⟩ => [(51, prop int)]
  | .iface ⟨1, 212⟩ => [(51, prop str)]
  -- f[U: Button]() -> Resource and f[U: I]() -> Resource
  | .iface ⟨1, 213⟩ => [(52, generic1 (did 84) [.cls ⟨.engine 7, []⟩] [] Res)]
  | .iface ⟨1, 214⟩ => [(52, generic1 (did 85) [.iface ⟨did 20, []⟩] [] Res)]
  -- f[U](x: int, other: Cell[U]) -> bool
  | .iface ⟨1, 215⟩ => [(52, generic1 (did 86) [] [int, Cell (pOf (did 86) 0)] bool)]
  -- f[U: Node]() -> Node2D
  | .iface ⟨1, 216⟩ => [(52, generic1 (did 87) isNode [] Node2D)]
  -- f[U](x: U), f[U: Node](x: Object) and f[U](x: Object)
  | .iface ⟨1, 246⟩ => [(52, generic1 (did 89) [] [pOf (did 89) 0] .void)]
  | .iface ⟨1, 247⟩ => [(52, generic1 (did 90) isNode [Obj] .void)]
  | .iface ⟨1, 248⟩ | .iface ⟨1, 249⟩ => [(52, generic1 (did 91) [] [Obj] .void)]
  -- f[U]() -> Object, and an f and a p whose own types have an error
  | .iface ⟨1, 241⟩ => [(52, generic1 (did 88) [] [] Obj)]
  | .iface ⟨1, 243⟩ => [(52, ⟨true, .unknown⟩)]
  | .iface ⟨1, 244⟩ => [(2, ⟨true, .unknown⟩)]
  -- the same p in a class, private
  | .cls (.script ⟨1, 225⟩) => [(2, ⟨false, .unknown⟩)]
  | o => (H.memberNames o).filterMap fun n => (H.member? o n).map (n, ·)

/-- `struct Wide_i: var a: Wide_(i+1); var b: Wide_(i+1)`, 40 deep. A search
that forgets what it has seen takes 2^40 steps. -/
def Wide (i : UInt32) : Ty := .struct_ ⟨2, i⟩ []

/-- `class Box[T] extends Node implements Source[T]`, and
`class IntBox extends Box[int]`. -/
def Box (t : Ty) : Ty := .cls (.script (did 230)) [t]
abbrev IntBox : Ty := .cls (.script (did 231)) []
/-- Two classes that extend `Box[I]`. -/
abbrev BoxI1 : Ty := .cls (.script (did 233)) []
abbrev BoxI2 : Ty := .cls (.script (did 234)) []
def Source (t : Ty) : Ty := .iface (did 232) [t]
/-- `struct Held[A]: var value: A = make[A]()`. -/
def Held (t : Ty) : Ty := .struct_ (did 271) [t]

def G : Hier := { H with
  cls? := fun
    | .engine 40 => some { base := some ⟨.engine 4, []⟩, depth := 2 }
    | .script ⟨1, 230⟩ => some
        { typeParams := [par (did 230) 0], base := some ⟨.engine 4, []⟩,
          implements := [⟨did 232, [pOf (did 230) 0]⟩], depth := 2 }
    | .script ⟨1, 231⟩ => some { base := some ⟨.script (did 230), [int]⟩, depth := 3 }
    | .script ⟨1, 233⟩ | .script ⟨1, 234⟩ => some { base := some ⟨.script (did 230), [I]⟩, depth := 3 }
    -- Script classes that add nothing to the engine's class 40, and to `Button`
    | .script ⟨1, 223⟩ => some { base := some ⟨.engine 40, []⟩, depth := 3 }
    | .script ⟨1, 224⟩ => some { base := some ⟨.engine 7, []⟩, depth := 4 }
    | .script ⟨1, n⟩ =>
      if 220 ≤ n ∧ n ≤ 222 ∨ n = 225 then some { base := some ⟨.engine 4, []⟩, depth := 2 }
      else H.cls? (.script ⟨1, n⟩)
    | c => H.cls? c
  iface? := fun
    -- interfaces that extend `MakesOwn` and one of the next two, and one that
    -- extends the interfaces with `var p: int` and `var p: float`
    | ⟨1, 240⟩ => some { parents := [⟨did 22, []⟩, ⟨did 241, []⟩], depth := 1 }
    | ⟨1, 242⟩ => some { parents := [⟨did 22, []⟩, ⟨did 243, []⟩], depth := 1 }
    | ⟨1, 245⟩ => some { parents := [⟨did 205, []⟩, ⟨did 206, []⟩], depth := 1 }
    -- 249 extends 247 and declares `f` again
    | ⟨1, 249⟩ => some { parents := [⟨did 247, []⟩], depth := 1 }
    | ⟨1, 241⟩ | ⟨1, 243⟩ | ⟨1, 244⟩ | ⟨1, 246⟩ | ⟨1, 247⟩ | ⟨1, 248⟩ => some { depth := 0 }
    | ⟨1, 232⟩ => some { typeParams := [par (did 232) 0], depth := 0 }
    | ⟨1, n⟩ => if 200 ≤ n ∧ n ≤ 216 then some { depth := 0 } else H.iface? ⟨1, n⟩
    | _ => none
  struct? := fun
    | ⟨1, 271⟩ => some ⟨[par (did 271) 0], [⟨1, true⟩]⟩
    | ⟨2, i⟩ =>
      if i < 40 then some ⟨[], [⟨1, false⟩, ⟨2, false⟩]⟩
      else if i = 40 then some ⟨[], [⟨3, false⟩]⟩ else none
    | s => H.struct? s
  fieldTy? := fun
    | ⟨1, 271⟩, 1 => some (pOf (did 271) 0)
    | ⟨2, i⟩, f =>
      if i < 40 ∧ (f = 1 ∨ f = 2) then some (Wide (i + 1)) else if i = 40 ∧ f = 3 then some int else none
    | s, f => H.fieldTy? s f
  memberNames := fun o => (members o).map (·.1)
  member? := fun o n => (members o).lookup n
  declCount _ := 50 }

/-! Lookups are answered when they are asked for, and in the compiler an answer
may cost the analysis of another file. A lookup below that a verdict does not
need takes longer than the time limit of a table. -/

def spin : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => spin n (a + 1)
def late {α : Type} (a : α) (seed : UInt32) : Option α :=
  if spin 10000000000 seed.toNat = 0 then none else some a

/-- Members are never needed where one type is below the other, where no
interface takes part, where the bases already exclude each other, or where no
name is common. -/
def NoMembers : Hier := { G with member? := fun _ n => late (prop int) n }

/-- `struct Early: var a: Task[int]; var b: ...`. -/
def Early : Ty := .struct_ (did 270) []
def NoField : Hier := { G with
  struct? := fun s => if s = did 270 then some ⟨[], [⟨1, false⟩, ⟨2, false⟩]⟩ else G.struct? s
  fieldTy? := fun s f =>
    if s = did 270 then (if f = 1 then some (.task int) else late int f) else G.fieldTy? s f }

/-- 1000 structs, each with a field of the next one's type and one of its
parameter's. -/
def Long (i : UInt32) (t : Ty) : Ty := .struct_ ⟨3, i⟩ [t]
def Deep : Hier := { G with
  struct? := fun s =>
    if s.file = 3 ∧ s.path < 1000 then some ⟨[par s 0], [⟨1, false⟩, ⟨2, false⟩]⟩ else G.struct? s
  fieldTy? := fun s f =>
    if s.file = 3 ∧ s.path < 1000 then
      if f = 1 then some (pOf s 0) else if s.path = 999 then some int
      else some (Long (s.path + 1) (arr (pOf s 0)))
    else G.fieldTy? s f
  declCount _ := 1050 }

end SpecAudit.Dec
