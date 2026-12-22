import Types.Dec.Order
import Types.Dec.Cap
import Types.Dec.Finite
import Types.Dec.Meet
import Types.Dec.Conv
import Types.Dec.Common
import Types.Dec.Shape
import Types.Dec.Wf
import Migrate.Solve
import Migrate.Check

/-
What the functions of the type layer and of the migration have to satisfy. A
goal that builds on functions of another problem takes their goals as
premises, so the problems can be solved at the same time.
-/

namespace Problems
open Types

/-! ## P40, P41, P42: the order, capabilities, finite values -/

def SubGoal : Prop :=
  ∀ H, Shaped H → ∀ Δ s t, sub H Δ s t = true ↔ Sub H Δ s t

def KeepsGoal : Prop :=
  ∀ H, Shaped H → ∀ Δ s t, keeps H Δ s t = true ↔ Keeps H Δ s t

def HasGoal : Prop :=
  ∀ H, Shaped H → ∀ Δ P t, ShapedTy H Δ t → (has H Δ P t = true ↔ Has H Δ P t)

def FiniteGoal : Prop :=
  ∀ H, Shaped H → ∀ Δ Φ t, ShapedTy H Δ t → (finite H Φ t = true ↔ Finite H (Φ · = true) t)

/-! ## P43: constraints, methods, object types -/

def SatisfiesGoal : Prop :=
  SubGoal → HasGoal → ∀ H, Shaped H → ∀ Δ ps args, (∀ a ∈ args, ShapedTy H Δ a) →
    (satisfies H Δ ps args = true ↔ Satisfies H Δ ps args)

def ReplacesGoal : Prop :=
  SubGoal → KeepsGoal → HasGoal → ∀ H, Shaped H → ∀ Δ F G,
    replaces H Δ F G = true ↔ Replaces H Δ F G

def FulfilsGoal : Prop :=
  SubGoal → KeepsGoal → HasGoal → ∀ H, Shaped H → ∀ Δ m r,
    fulfils H Δ m r = true ↔ Fulfils H Δ m r

def HasUpperGoal : Prop :=
  SubGoal → ∀ H, Shaped H → ∀ Δ ts, hasUpper H Δ ts = true ↔ HasUpper H Δ ts

def HasLowerGoal : Prop :=
  SubGoal → ∀ H, Shaped H → ∀ Δ ts, hasLower H Δ ts = true ↔ HasLower H Δ ts

def CanMeetGoal : Prop :=
  SubGoal → KeepsGoal → HasGoal → ∀ H, Shaped H → ∀ Δ s t,
    canMeet H Δ s t = true ↔ CanMeet H Δ s t

/-! ## P44: conversion, comparison, `as` -/

def ConvGoal : Prop :=
  SubGoal → KeepsGoal → HasGoal → ∀ H, Shaped H → ∀ Δ o s t k, (s ≠ .void → ShapedTy H Δ s) →
    (conv H Δ o s t = some k ↔ Conv H Δ o s t k)

def EqableGoal : Prop :=
  SubGoal → KeepsGoal → HasGoal → ∀ H, Shaped H → ∀ Δ o o' s t, (s ≠ .void → ShapedTy H Δ s) →
    (t ≠ .void → ShapedTy H Δ t) → (eqable H Δ o o' s t = true ↔ Eqable H Δ o o' s t)

def OrderableGoal : Prop :=
  SubGoal → KeepsGoal → HasGoal → ∀ H, Shaped H → ∀ Δ s t, (s ≠ .void → ShapedTy H Δ s) →
    (orderable H Δ s t = true ↔ Orderable H Δ s t)

def EncodesGoal : Prop :=
  SubGoal → KeepsGoal → HasGoal → ∀ H, Shaped H → ∀ Δ o t, (t ≠ .void → ShapedTy H Δ t) →
    (encodes H Δ o t = true ↔ Encodes H Δ o t)

def CastsToGoal : Prop :=
  SubGoal → KeepsGoal → HasGoal → CanMeetGoal → ∀ H, Shaped H → ∀ Δ s t r, ShapedTy H Δ s →
    ShapedTy H Δ t → (castsTo H Δ s t = some r ↔ CastsTo H Δ s t r)

/-- A conversion that a generic body makes, every instance makes too
(02:315), if by another rule: `X ⇒ Variant` at `X = Variant` changes
nothing. -/
def ConvSubstGoal : Prop :=
  ∀ H, Shaped H → ∀ Δ Δ' σ, Meets H Δ Δ' σ → Fills H Δ Δ' σ → ∀ o s t k,
    ShapedTy H Δ s → Conv H Δ o s t k → ∃ k', Conv H Δ' o (s.subst σ) (t.subst σ) k'

/-! ## P45: common types -/

def FitsGoal : Prop :=
  SubGoal → KeepsGoal → HasGoal → ConvGoal → ∀ H, Shaped H → ∀ Δ g t, ShapedEnv H Δ →
    ShapedSrc H Δ g → (fits H Δ g t = true ↔ Fits H Δ g t)

def CommonGoal : Prop :=
  SubGoal → KeepsGoal → HasGoal → ConvGoal → ∀ H, Shaped H → ∀ Δ gs t, ShapedEnv H Δ →
    (∀ g ∈ gs, ShapedSrc H Δ g) → (common H Δ gs = some t ↔ Common H Δ gs t)

/-! ## P46: shape -/

def ShapedTyGoal : Prop := ∀ H Δ t, shapedTy H Δ t = true ↔ ShapedTy H Δ t
def ShapedEnvGoal : Prop := ∀ H Δ, shapedEnv H Δ = true ↔ ShapedEnv H Δ
def ShapedClassGoal : Prop := ∀ H c e, shapedClass H c e = true ↔ ShapedClass H c e
def ShapedIfaceGoal : Prop := ∀ H e, shapedIface H e = true ↔ ShapedIface H e
def ShapedStructGoal : Prop := ∀ H s e, shapedStruct H s e = true ↔ ShapedStruct H s e
def ShapedEnumGoal : Prop := ∀ H e, shapedEnum H e = true ↔ ShapedEnum H e

/-! ## P49: constraints -/

def WfTyGoal : Prop :=
  ShapedTyGoal → SubGoal → HasGoal → SatisfiesGoal → ∀ H, Shaped H → ∀ Δ t, wfTy H Δ t = true ↔ WfTy H Δ t

def WfEnvGoal : Prop :=
  ShapedTyGoal → ShapedEnvGoal → SubGoal → KeepsGoal → HasGoal → SatisfiesGoal → CanMeetGoal → ∀ H, Shaped H → ∀ Δ,
    wfEnv H Δ = true ↔ WfEnv H Δ

/-! ## P47, P48: the migration -/

open Migrate in
/-- A round computes `Round`, and stops exactly when the run is over. -/
def RoundGoal : Prop :=
  SubGoal → KeepsGoal → HasGoal → ∀ H, Shaped H → ∀ (P : Type) (F : Facts P), WfFacts H F →
    ∀ a : Array Choice, a.size = F.size → Sane H (choices a) →
      match round H F a with
      | some b => b.size = F.size ∧ Round H F (choices a) (choices b)
      | none => Done H F (choices a)

open Migrate in
def FactsOkGoal : Prop :=
  ShapedTyGoal → ∀ H (P : Type) (F : Facts P), factsOk H F = true ↔ WfFacts H F

end Problems
