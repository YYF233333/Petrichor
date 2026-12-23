import Basis.EngineLexical
import Basis.Ranks

/-! Choices of 01: where the language takes another way than Godot, or one of several. -/

namespace Basis

/-! ## A minus before a power -/

/-- `-a ** b` for digits `a`, and whether the minus touches them. -/
structure MinusPower where
  touches : Bool
  a : Nat
  b : Nat

/-- With a blank behind it the minus is an operator, which binds looser than the power, also in Godot (`MinusOfNumber`). -/
def BlankIsOperator (rule : MinusPower → Int) : Prop := ∀ a b, rule ⟨false, a, b⟩ = -((a : Int) ^ b)

/-- 01 §1.5: `-2 ** 2` is `-4`, as `-x ** 2` is for an `x` of 2. -/
def minus_power : Choice MinusPower Int BlankIsOperator where
  what := "A minus is an operator, whether it touches a number or not, so -2 ** 2 is what -x ** 2 is. In Godot it is a part of the number that it touches, and -2 ** 2 is 4."
  reopen := "projects that are taken over have a negative number before `**` and mean its power, and the rewriting to `(-2) ** 2` misses one"
  taken m := -((m.a : Int) ^ m.b)
  other m := if m.touches then (-(m.a : Int)) ^ m.b else -((m.a : Int) ^ m.b)
  taken_meets _ _ := rfl
  other_meets _ _ := rfl
  source m := s!"func f() -> int: return -{if m.touches then "" else " "}{m.a} ** {m.b}"
  example_ := ⟨true, 2, 2⟩
  apart := by decide

/-! ## An `else` that two could take -/

/-- The `if`s of a line that end where an `else` begins the next one, from the outer to the inner: whether each could still take it. -/
abbrev Takers := List Bool

/-- If one alone can take the `else`, it does, also in Godot (`ElseOne`). -/
def OneTakes (rule : Takers → Option Nat) : Prop :=
  ∀ before after : Nat, rule (List.replicate before false ++ true :: List.replicate after false) = some before

/-- The number of the only one that can take it, or none. -/
def onlyTaker (all : Takers) : Option Nat :=
  if all.count true = 1 then some (all.idxOf true) else none

/-- The number of the last one that can take it. -/
def lastTaker : Takers → Option Nat
  | [] => none
  | one :: more => match lastTaker more with
    | some n => some (n + 1)
    | none => if one then some 0 else none

theorem lastTaker_none (n : Nat) : lastTaker (List.replicate n false) = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, lastTaker, ih]

theorem onlyTaker_meets : OneTakes onlyTaker := by
  intro before after
  have count : (List.replicate before false ++ true :: List.replicate after false).count true = 1 := by
    simp [List.count_append, List.count_replicate]
  have place : (List.replicate before false ++ true :: List.replicate after false).idxOf true = before := by
    rw [List.idxOf_append]
    simp [List.mem_replicate]
  simp [onlyTaker, count, place]

theorem lastTaker_meets : OneTakes lastTaker := by
  intro before after
  induction before with
  | zero => simp [lastTaker, lastTaker_none]
  | succ n ih => simp [List.replicate_succ, lastTaker, ih]

/-- 01 §1.2.3: an `else` that two could take is refused. -/
def two_takers : Choice Takers (Option Nat) OneTakes where
  what := "An `else` in the next line that two `if`s of one line could take is refused. It stands as far in as the outer one, and Godot gives it to the inner one (ElseTwo)."
  reopen := "projects have such lines and mean the inner `if`, so that the refusal finds nothing"
  taken := onlyTaker
  other := lastTaker
  taken_meets := onlyTaker_meets
  other_meets := lastTaker_meets
  source all := String.join (all.map fun open_ => if open_ then "if a: " else "else: if a: ") ++ "b()\nelse: c()"
  example_ := [true, true]
  apart := by decide

end Basis
