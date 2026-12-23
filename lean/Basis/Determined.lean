import Basis.Model

/-
Which rules their base determines: the four things that `Determined` asks for.
-/

namespace Basis
open Types

universe u

/-- `rule` follows from its base, and is not only described beside it:
1. the base can be met,
2. by `rule`,
3. and by nothing else,
4. and each choice is needed: without it another rule meets the rest. -/
structure Determined {α : Type u} (Principles : α → Prop) (Choices : List (α → Prop)) (rule : α) : Prop where
  holds : Principles rule ∧ ∀ c ∈ Choices, c rule
  only : ∀ r, Principles r → (∀ c ∈ Choices, c r) → r = rule
  needed : ∀ c ∈ Choices, ∃ r, Principles r ∧ (∀ d ∈ Choices, d = c ∨ d r) ∧ r ≠ rule

/-- Without a choice there is nothing more to show. -/
theorem Determined.plain {α : Type u} {P : α → Prop} {rule : α} (h : ∀ r, P r ↔ r = rule) : Determined P [] rule :=
  ⟨⟨(h rule).mpr rfl, nofun⟩, fun r p _ => (h r).mp p, nofun⟩

section
variable {H : Hier} {Δ : Env}

/-- A type that the declarations allow, or `void` as a result. -/
abbrev Legal (H : Hier) (Δ : Env) := { t : Ty // Good H Δ t }
abbrev Shape (H : Hier) (Δ : Env) := { t : Ty // ShapedTy H Δ t }

theorem two_ext {α : Type} {r s : α → α → Prop} (h : ∀ a b, r a b ↔ s a b) : r = s := funext fun a => funext fun b => propext (h a b)

/-! ## 02 §2.6 -/

/-- `⊑` (02 §2.6.2 item 3): it promises nothing that some world breaks (3), and refuses nothing that holds in all (4.22). -/
theorem keeps_determined (wf : Shaped H) : Determined
    (fun r : Legal H Δ → Legal H Δ → Prop =>
      (∀ s t, r s t → ∀ (W : World H Δ) v, W.Is s.1 v → W.Is t.1 v) ∧ ∀ s t, (∀ (W : World H Δ) v, W.Is s.1 v → W.Is t.1 v) → r s t) []
    (fun s t => Keeps H Δ s.1 t.1) :=
  .plain fun _ => ⟨fun ⟨a, b⟩ => two_ext fun s t => ⟨fun h => (keeps_derived wf s.2 t.2).mpr (a s t h), fun h => b s t ((keeps_derived wf s.2 t.2).mp h)⟩,
    fun e => e ▸ ⟨fun s t h => (keeps_derived wf s.2 t.2).mp h, fun s t h => (keeps_derived wf s.2 t.2).mpr h⟩⟩

/-- `≤` between references to objects (02 §2.6.2 item 2), by the same two. -/
theorem below_determined (wf : Shaped H) : Determined
    (fun r : { t : Ty // ShapedTy H Δ t ∧ IsObject Δ t } → Shape H Δ → Prop =>
      (∀ s t, r s t → ∀ (W : World H Δ) v, W.Is s.1 v → W.Is t.1 v) ∧ ∀ s t, (∀ (W : World H Δ) v, W.Is s.1 v → W.Is t.1 v) → r s t) []
    (fun s t => Sub H Δ s.1 t.1) :=
  .plain fun _ => ⟨fun ⟨a, b⟩ => funext fun s => funext fun t => propext
      ⟨fun h => (below_derived wf s.2.1 t.2 s.2.2).mpr (a s t h), fun h => b s t ((below_derived wf s.2.1 t.2 s.2.2).mp h)⟩,
    fun e => e ▸ ⟨fun s t h => (below_derived wf s.2.1 t.2 s.2.2).mp h, fun s t h => (below_derived wf s.2.1 t.2 s.2.2).mpr h⟩⟩

/-- One type (02 §2.6.2 item 1): two types are one just where no world tells them apart. -/
theorem same_determined (wf : Shaped H) : Determined
    (fun r : Shape H Δ → Shape H Δ → Prop =>
      (∀ s t, r s t → ∀ (W : World H Δ) v, W.Is s.1 v ↔ W.Is t.1 v) ∧ ∀ s t, (∀ (W : World H Δ) v, W.Is s.1 v ↔ W.Is t.1 v) → r s t) []
    (fun s t => s.1 = t.1) :=
  .plain fun _ => ⟨fun ⟨a, b⟩ => two_ext fun s t => ⟨fun h => (same_derived wf s.2 t.2).mpr (a s t h), fun h => b s t ((same_derived wf s.2 t.2).mp h)⟩,
    fun e => e ▸ ⟨fun s t h => (same_derived wf s.2 t.2).mp h, fun s t h => (same_derived wf s.2 t.2).mpr h⟩⟩

theorem keeps_determined_met : ∃ p : Prop, p := ⟨_, keeps_determined (Δ := []) SpecAudit.shaped⟩
met keeps_determined by keeps_determined_met
theorem below_determined_met : ∃ p : Prop, p := ⟨_, below_determined (Δ := []) SpecAudit.shaped⟩
met below_determined by below_determined_met
theorem same_determined_met : ∃ p : Prop, p := ⟨_, same_determined (Δ := []) SpecAudit.shaped⟩
met same_determined by same_determined_met

/-! ## 03 §3.1.1 -/

/-- The assignments between two of the engine's own types that are taken: only those of GDScript (4.231); one that makes one value of two
or another container only as a written exception (7.131), and the exceptions on the list are two; and each other one of GDScript's (4.231). -/
def TableBase (gives : Question → String) (r : Types.Builtin → Types.Builtin → Prop) : Prop :=
  (∀ s t, r s t → s ≠ t ∧ Assigns gives s t) ∧
  (∀ s t, r s t → MakesOne gives s t ∨ Renews gives s t → (s, t) ∈ wholes ++ paths) ∧
  ∀ s t, s ≠ t → Assigns gives s t → ¬ (MakesOne gives s t ∨ Renews gives s t) → r s t

def tableRule (s t : Types.Builtin) : Prop := Types.Widens SpecAudit.H (.builtin s) (.builtin t)

theorem widens_apart {s t : Types.Builtin} (h : tableRule s t) : s ≠ t := by rintro rfl; cases h

theorem table_facts {gives} (takes : Takes gives) (loses : Loses gives) (copies : Copies gives) (bools : BoolKept gives) (keep : Kept gives) {s t : Types.Builtin} (ne : s ≠ t) :
    tableRule s t ↔ Assigns gives s t ∧ (MakesOne gives s t ∨ Renews gives s t → (s, t) ∈ wholes ++ paths) := by
  refine (table_derived takes loses copies bools keep ne).trans (and_congr_right fun _ => ?_)
  simp [rounds, tidies]

/-- The table is determined by GDScript, principles 4.231 and 7.131, and two choices: whole numbers round, and a text becomes a path. -/
theorem table_determined {gives} (takes : Takes gives) (loses : Loses gives) (copies : Copies gives) (bools : BoolKept gives) (keep : Kept gives) :
    Determined (TableBase gives) [fun r => ∀ p ∈ wholes, r p.1 p.2, fun r => ∀ p ∈ paths, r p.1 p.2] tableRule := by
  have facts {s t : Types.Builtin} (ne : s ≠ t) := table_facts takes loses copies bools keep (s := s) (t := t) ne
  have holds : TableBase gives tableRule := ⟨fun s t h => ⟨widens_apart h, ((facts (widens_apart h)).mp h).1⟩, fun s t h l => ((facts (widens_apart h)).mp h).2 l,
    fun s t ne a n => (facts ne).mpr ⟨a, fun l => absurd l n⟩⟩
  have some_ : (∀ p ∈ wholes, tableRule p.1 p.2) ∧ ∀ p ∈ paths, tableRule p.1 p.2 := by
    constructor <;> intro p m <;> simp only [wholes, paths, List.mem_cons, List.not_mem_nil, or_false] at m
    · rcases m with rfl | rfl | rfl | rfl | rfl <;> constructor
    · subst m; constructor
  have lossy {p : Pair} (m : p ∈ wholes ++ paths) : MakesOne gives p.1 p.2 := by
    have : ∀ p ∈ wholes ++ paths, p ∈ losses.map (·.types) ∧ p.1 ≠ .bool := by decide +kernel
    exact makes_one loses (this p m).1 (this p m).2
  -- Without one of the choices, the rule that leaves its assignments out meets the rest.
  have without (out keepIn : List Pair) (sub : ∀ p ∈ out, p ∈ wholes ++ paths) (apart : ∀ p ∈ keepIn, p ∉ out) (all : ∀ p ∈ keepIn, tableRule p.1 p.2)
      (one : ∃ p, p ∈ out ∧ tableRule p.1 p.2) : ∃ r, TableBase gives r ∧ (∀ p ∈ keepIn, r p.1 p.2) ∧ r ≠ tableRule := by
    refine ⟨fun s t => tableRule s t ∧ (s, t) ∉ out, ⟨fun s t h => holds.1 s t h.1, fun s t h => holds.2.1 s t h.1, fun s t ne a n => ⟨holds.2.2 s t ne a n, fun m => ?_⟩⟩,
      fun p m => ⟨all p m, apart p m⟩, fun e => ?_⟩
    · exact n (.inl (lossy (sub _ m)))
    · obtain ⟨p, m, h⟩ := one
      exact ((congrFun (congrFun e p.1) p.2).mpr h).2 m
  refine ⟨⟨holds, by simpa using some_⟩, fun r b c => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at c
    refine two_ext fun s t => ⟨fun h => (facts (b.1 s t h).1).mpr ⟨(b.1 s t h).2, b.2.1 s t h⟩, fun h => ?_⟩
    by_cases l : MakesOne gives s t ∨ Renews gives s t
    · rcases List.mem_append.mp (holds.2.1 s t h l) with m | m
      · exact c.1 (s, t) m
      · exact c.2 (s, t) m
    · exact b.2.2 s t (widens_apart h) (holds.1 s t h).2 l
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · obtain ⟨r, b, k, n⟩ := without wholes paths (fun _ => List.mem_append_left _) (by decide) some_.2 ⟨(.int, .float), by decide, .int⟩
      exact ⟨r, b, ⟨.inl trivial, .inr k⟩, n⟩
    · obtain ⟨r, b, k, n⟩ := without paths wholes (fun _ => List.mem_append_right _) (by decide) some_.1 ⟨(.string, .nodePath), by decide, .toPath⟩
      exact ⟨r, b, ⟨.inr k, .inl trivial⟩, n⟩

/-- `X ⇒ X??…`: one function (03 §3.1.1 item 3), of all that give a value of the target. -/
theorem wrap_determined (m : Nat) : Determined (fun w : Wrap m => w.Same ∧ ∀ A, Apart (w A)) [] (fun _ a => full a m) :=
  .plain fun w => ⟨fun ⟨s, a⟩ => funext fun A => funext fun x => wrap_unique w s a A x, fun e => e ▸ wrap_meets m⟩

/-- `S? ⇒ T?` where `S ⇒ T`. -/
theorem inside_determined : Determined (fun u : Inside => u.Same ∧ ∀ A : Type, Apart (u A A id)) [] (fun _ _ f o => o.map f) :=
  .plain fun u => ⟨fun ⟨s, a⟩ => funext fun A => funext fun B => funext fun f => funext fun o => inside_unique u s a A B f o, fun e => e ▸ inside_meets⟩

/-- `Result` and `Settled`, side by side (03 §3.1.1 item 4). -/
theorem sides_determined : Determined Sides.Same [] (fun _ _ _ _ f g r => r.map f g) :=
  .plain fun u => ⟨fun s => funext fun A => funext fun B => funext fun E => funext fun F => funext fun f => funext fun g => funext fun r =>
    sides_unique u s A B E F f g r, fun e => e ▸ sides_meets⟩

/-- `T? ⇒ Variant?`: a value that is there goes in by its form, an empty one is empty or `NIL`, and two values stay two. That it is empty
is a choice. -/
theorem nullable_determined {T V : Type} (nil : V) (form : T → V) (k : Apart form) (n : ∀ t, form t ≠ nil) : Determined
    (fun f : Option T → Option V => (∀ t, f (some t) = some (form t)) ∧ (f none = none ∨ f none = some nil) ∧ Apart f) [fun f => f none = none] (stays form) := by
  have apart : Apart (stays form) := by
    intro a b h; cases a <;> cases b <;> simp [stays] at h ⊢; exact k _ _ h
  refine ⟨⟨⟨fun _ => rfl, .inl rfl, apart⟩, by simp [stays]⟩, fun r b c => ?_, ?_⟩
  · funext o
    cases o with
    | none => simpa [stays] using c
    | some t => exact b.1 t
  · simp only [List.mem_singleton, forall_eq]
    exact ⟨pressed nil form, ⟨fun _ => rfl, .inr rfl, fun a b h => (nullable_crosses nil form k).mpr n _ _ (Option.some.inj h)⟩, .inl trivial, fun e => nomatch congrFun e none⟩

theorem nullable_determined_met : ∃ p : Prop, p := ⟨_, nullable_determined 0 Nat.succ (fun _ _ => Nat.succ.inj) fun _ => nofun⟩
met nullable_determined by nullable_determined_met

/-! ## 03 §3.1.3 -/

/-- Which two classes exclude each other: allowed is what some object can be (4.22), and nothing else (3). -/
theorem bases_determined (wf : Shaped H) : Determined
    (fun r : { t : Ty // ShapedTy H [] t ∧ ∃ c as, t = .cls c as } → { t : Ty // ShapedTy H [] t ∧ ∃ c as, t = .cls c as } → Prop =>
      ∀ s t, r s t ↔ ∃ o : OneObject H, o.Is s.1 ∧ o.Is t.1) [] (fun s t => BasesMeet H [] s.1 t.1) := by
  have eq (s t : { t : Ty // ShapedTy H [] t ∧ ∃ c as, t = .cls c as }) : BasesMeet H [] s.1 t.1 ↔ ∃ o : OneObject H, o.Is s.1 ∧ o.Is t.1 := by
    obtain ⟨_, w, _, _, rfl⟩ := s
    obtain ⟨_, w', _, _, rfl⟩ := t
    exact bases_derived wf w w'
  exact .plain fun _ => ⟨fun h => two_ext fun s t => (h s t).trans (eq s t).symm, fun e => e ▸ eq⟩

theorem bases_determined_met : ∃ p : Prop, p := ⟨_, bases_determined SpecAudit.shaped⟩
met bases_determined by bases_determined_met

end
end Basis
