import Basis.EngineLexical
import Basis.Determined
import Basis.Ranks
import Grammar.Words

/-! Choices of 01: where the language takes another way than Godot, or one of several. -/

namespace Basis

/-- What is known of a rule for a text with two readings, before the choice between them: it keeps to `Meets`, and gives each input one
of the two. That there is no third reading stands here and is not derived. -/
def OneOfTwo {Input Out : Type} {Meets : (Input → Out) → Prop} (c : Choice Input Out Meets) (rule : Input → Out) : Prop :=
  Meets rule ∧ ∀ i, rule i = c.taken i ∨ rule i = c.other i

/-- So nothing but the choice settles the rule. -/
theorem settled {Input Out : Type} {Meets : (Input → Out) → Prop} (c : Choice Input Out Meets) : Determined (OneOfTwo c) [⟨c, id⟩] c.taken where
  holds := ⟨⟨c.taken_meets, fun _ => .inl rfl⟩, fun e m i _ => by cases List.mem_singleton.mp m; rfl⟩
  only r p s := funext fun i => by
    by_cases same : c.taken i = c.other i
    · exact (p.2 i).elim id (·.trans same.symm)
    · exact s ⟨c, id⟩ (List.mem_singleton.mpr rfl) i same
  needed i h := by
    have : i = 0 := by simpa using h
    subst this
    refine ⟨c.other, ⟨c.other_meets, fun _ => .inr rfl⟩, fun j e found other => ?_, fun same => c.apart (congrFun same c.example_).symm⟩
    cases j with
    | zero => exact absurd rfl other
    | succ j => simp at found

/-! ## A minus before a power -/

/-- `-a ** b` for digits `a`, and whether the minus touches them. -/
structure MinusPower where
  touches : Bool
  a : Nat
  b : Nat

/-- With a blank behind it the minus is an operator, which binds looser than the power, also in Godot (`MinusOfNumber`). -/
def BlankIsOperator (rule : MinusPower → Int) : Prop := ∀ a b, rule ⟨false, a, b⟩ = -((a : Int) ^ b)

/-- 01 §1.5: a minus is applied behind the power. -/
def minusLast (m : MinusPower) : Int := -((m.a : Int) ^ m.b)

/-- `-2 ** 2` is `-4`, as `-x ** 2` is for an `x` of 2. -/
def minus_power : Choice MinusPower Int BlankIsOperator where
  what := "A minus is an operator, whether it touches a number or not, so -2 ** 2 is what -x ** 2 is. In Godot it is a part of the number that it touches, and -2 ** 2 is 4. A change of Godot that makes it an operator there too is under review (godot#115630)."
  reopen := "projects that are taken over have a negative number before `**` and mean its power, and the rewriting to `(-2) ** 2` misses one. When Godot has made its change, the rewriting has to go for projects of that version"
  taken := minusLast
  other m := if m.touches then (-(m.a : Int)) ^ m.b else -((m.a : Int) ^ m.b)
  taken_meets _ _ := rfl
  other_meets _ _ := rfl
  source m := s!"func f() -> int: return -{if m.touches then "" else " "}{m.a} ** {m.b}"
  example_ := ⟨true, 2, 2⟩
  apart := by decide
  bears := [`Basis.minusLast]

theorem minusLast_determined : Determined (OneOfTwo minus_power) [⟨minus_power, id⟩] minusLast := settled minus_power

/-! ## A number with a fraction -/

/-- `digits * 10 ^ ten`, as `0.1` is 1 and -1. -/
structure Fraction where
  digits : Nat
  ten : Int

/-- A whole number to 53 bits, of two that are as near the even one. -/
def to53 (n : Nat) : Nat :=
  let unit := 2 ^ (n.log2 - 52)
  let whole := n / unit
  let rest := 2 * (n % unit)
  (if rest > unit ∨ (rest = unit ∧ whole % 2 = 1) then whole + 1 else whole) * unit

/-- Up to 15 digits and a power of ten that is exact itself, Godot gives the nearest number, too. -/
def NearestWhereShort (rule : Fraction → UInt64) : Prop :=
  ∀ x, x.digits < 2 ^ 53 → x.ten.natAbs ≤ 22 → rule x = Grammar.nearest x.digits x.ten

/-- 01 §1.3.2: the binary64 that is nearest to what is written. -/
def nearestTo (x : Fraction) : UInt64 := Grammar.nearest x.digits x.ten

/-- The other one rounds the digits first and the result again, which is
the first of the steps in which Godot goes wrong (String::to_float, core/string/ustring.cpp); its powers of ten are rounded as well. -/
def nearest_number : Choice Fraction UInt64 NearestWhereShort where
  what := "A number with a fraction is the nearest one that a float can be. Godot reads numbers of up to 12 digits without an exponent so, and others in steps that each round. Of 5,000 random ones each, 1,344 with 17 digits and 474 with an exponent up to 30 came out next to the nearest one, and 2,684 with an exponent of 100 and more, of which 328 further off or as 0. Zeros behind the point count as digits, so that 0.0000000000000000271 becomes 2e-17, and an exponent of more than 32 bits gives any number. Here one written number has one meaning, whatever steps read it."
  reopen := "a project that is taken over depends on what Godot makes of such a number"
  taken := nearestTo
  other x := if x.digits < 2 ^ 53 then Grammar.nearest x.digits x.ten else Grammar.nearest (to53 x.digits) x.ten
  taken_meets _ _ _ := rfl
  other_meets x h _ := by simp [h]
  source x := s!"func f() -> float: return {x.digits}e{x.ten}"
  -- 9007199254740993.0, which Godot takes for another number than 9007199254740992.0 (FloatNearest).
  example_ := ⟨90071992547409930, -1⟩
  apart := by decide +kernel
  bears := [`Basis.nearestTo]

theorem nearestTo_determined : Determined (OneOfTwo nearest_number) [⟨nearest_number, id⟩] nearestTo := settled nearest_number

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
  what := "An `else` in the next line that two `if`s of one line could take is refused. It stands as far in as the outer one, and Godot gives it to the inner one (ElseTwo), which its developers call easy to misread (godot#115319)."
  reopen := "projects have such lines and mean the inner `if`, so that the refusal finds nothing"
  taken := onlyTaker
  other := lastTaker
  taken_meets := onlyTaker_meets
  other_meets := lastTaker_meets
  source all := String.join (all.map fun open_ => if open_ then "if a: " else "else: if a: ") ++ "b()\nelse: c()"
  example_ := [true, true]
  apart := by decide
  bears := [`Basis.onlyTaker]

theorem onlyTaker_determined : Determined (OneOfTwo two_takers) [⟨two_takers, id⟩] onlyTaker := settled two_takers

end Basis
