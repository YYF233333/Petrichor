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
  declCount _ := 50 }

/-! Lookups are answered when they are asked for, and in the compiler an answer
may cost the analysis of another file. A lookup below that a verdict does not
need takes longer than the time limit of a table. -/

def spin : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => spin n (a + 1)
def late {α : Type} (a : α) (seed : UInt32) : Option α :=
  if spin 10000000000 seed.toNat = 0 then none else some a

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
