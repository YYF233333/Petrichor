import CoreK.Check

/-! The four correctness goals in docs/compiler-goals.md share one specification
and one compiler. This module states the goals without proving them. -/

set_option autoImplicit false
namespace CompilerGoals

inductive Result (Artifact Diagnostic Gap : Type) where
  | ok (a : Artifact)
  | invalid (d : Diagnostic)
  | unsupported (g : Gap)

variable {Project Meaning Artifact Diagnostic Gap : Type}
variable {Context Execution Observation Prefix Query Facts Answer : Type}

/-- Fix the specification independently of `compile`. In particular, `allowed`
cannot assume away errors that the language requires Petrichor to catch. -/
structure Goals
    (valid : Project → Meaning → Prop)
    (describes : Project → Meaning → Artifact → Prop)
    (core : Artifact → CoreK.Program)
    (diagnosis : Project → Diagnostic → Prop)
    (limitation : Project → Gap → Prop)
    (allowed : Project → Context → Prop)
    (source : Project → Meaning → Context → Observation → Prop)
    (run : Artifact → Context → Execution → Prop)
    (observe : Execution → Observation)
    (prefixOf : Prefix → Execution → Prop)
    (safe : Artifact → Context → Prefix → Prop)
    (boundary : Project → Query → Facts)
    (answer : Project → Query → Answer)
    (published : Artifact → Query → Answer)
    (compile : Project → Result Artifact Diagnostic Gap) : Prop where

  /-- An implementation gap makes no claim about the legality of the source. -/
  soundness : ∀ p, match compile p with
    | .ok a => (∃ m, valid p m ∧ describes p m a) ∧ CoreK.check (core a) = .ok ()
    | .invalid d => (¬ ∃ m, valid p m) ∧ diagnosis p d
    | .unsupported g => limitation p g

  /-- One source meaning must account for every run. The specification determines
  which observations matter and can allow several outcomes for that meaning. -/
  preservation : ∀ p a, compile p = .ok a →
    ∃ m, valid p m ∧ describes p m a ∧
      (∃ h, allowed p h) ∧
      ∀ h, allowed p h →
        (∃ e, run a h e) ∧ (∀ e, run a h e → source p m h (observe e))

  /-- Check Petrichor's safety obligations on each prefix of the actual run,
  including steps that are invisible to `observe`. -/
  safety : ∀ p a, compile p = .ok a →
    ∀ h, allowed p h → ∀ e, run a h e →
      ∀ s, prefixOf s e → safe a h s

  /-- For each static judgment, the specification fixes the facts it may depend on. -/
  locality :
    (∀ p p' q, boundary p q = boundary p' q → answer p q = answer p' q) ∧
    (∀ p a, compile p = .ok a → ∀ q, published a q = answer p q)

end CompilerGoals
