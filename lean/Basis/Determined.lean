import Basis.Convert
import Basis.Test

/-
Which rules their base determines: the four things that `Determined` asks for.
-/

namespace Basis
open Types

universe u

/-- A registered choice, and how to read off a rule what the choice asks. -/
structure Entry (α : Type u) where
  {Input Out : Type}
  {Meets : (Input → Out) → Prop}
  choice : Choice Input Out Meets
  read : α → Input → Out

/-- The rule does as the choice says wherever its two candidates differ. -/
def Entry.Says {α : Type u} (e : Entry α) (rule : α) : Prop := ∀ i, e.choice.taken i ≠ e.choice.other i → e.read rule i = e.choice.taken i

/-- `rule` follows from its base, and is not only described beside it:
1. the base can be met,
2. by `rule`,
3. and by nothing else,
4. and each choice is needed: without the entry at its place another rule meets the rest. -/
structure Determined {α : Type u} (Principles : α → Prop) (Choices : List (Entry α)) (rule : α) : Prop where
  holds : Principles rule ∧ ∀ e ∈ Choices, e.Says rule
  only : ∀ r, Principles r → (∀ e ∈ Choices, e.Says r) → r = rule
  needed : ∀ i, i < Choices.length → ∃ r, Principles r ∧ (∀ j e, Choices[j]? = some e → j ≠ i → e.Says r) ∧ r ≠ rule

/-- So no choice stands twice, also not in other words, and none follows from the others. -/
theorem Determined.none_follows {α : Type u} {P : α → Prop} {cs : List (Entry α)} {rule : α} (h : Determined P cs rule) {i : Nat} {e : Entry α}
    (at_ : cs[i]? = some e) (follows : ∀ r, P r → (∀ j d, cs[j]? = some d → j ≠ i → d.Says r) → e.Says r) : False := by
  obtain ⟨r, p, rest, n⟩ := h.needed i (List.getElem?_eq_some_iff.mp at_).1
  refine n (h.only r p fun d m => ?_)
  obtain ⟨j, e'⟩ := List.getElem?_of_mem m
  by_cases s : j = i
  · subst s
    cases at_.symm.trans e'
    exact follows r p rest
  · exact rest j d e' s

/-- Without a choice there is nothing more to show. -/
theorem Determined.plain {α : Type u} {P : α → Prop} {rule : α} (h : ∀ r, P r ↔ r = rule) : Determined P [] rule :=
  ⟨⟨(h rule).mpr rfl, nofun⟩, fun r p _ => (h r).mp p, nofun⟩

section
variable {H : Hier} {Δ : Env}

/-- A type that the declarations allow, or `void` as a result. -/
abbrev Legal (H : Hier) (Δ : Env) := { t : Ty // Good H Δ t }
abbrev Shape (H : Hier) (Δ : Env) := { t : Ty // ShapedTy H Δ t }

theorem two_eq {α β : Type} {γ : Type} {r s : α → β → γ} (h : ∀ a b, r a b = s a b) : r = s := funext fun a => funext fun b => h a b
theorem two_ext {α : Type} {r s : α → α → Prop} (h : ∀ a b, r a b ↔ s a b) : r = s := funext fun a => funext fun b => propext (h a b)

/-! ## 02 §2.6 -/

/-- `⊑` (02 §2.6.2 item 3): it promises nothing that some world breaks (A6.1), and refuses nothing that holds in all (A2.3).

The base: `World` (Upcast.lean), 43 lines, and the two sentences here. What the type leaves out: time. `World.Is` has no moment, since a
type says nothing of whether an object is alive or a script still on it (A3.2, A3.2). And it has the same value on both sides, as a value
that goes up is not made over (02 §2.6.2 item 3).

`World` has no law for a class with type arguments, a struct, an enum with values or a record. So `⊑` between two of these is refused
because nothing speaks for it, and not because something speaks against it (`record_could`). -/
theorem keeps_determined : Determined
    (fun r : Legal H Δ → Legal H Δ → Prop =>
      (∀ s t, r s t → ∀ (W : World H Δ) v, W.Is s.1 v → W.Is t.1 v) ∧ ∀ s t, (∀ (W : World H Δ) v, W.Is s.1 v → W.Is t.1 v) → r s t) []
    (fun s t => Keeps H Δ s.1 t.1) :=
  .plain fun _ => ⟨fun ⟨a, b⟩ => two_ext fun s t => ⟨fun h => (keeps_derived s.2 t.2).mpr (a s t h), fun h => b s t ((keeps_derived s.2 t.2).mp h)⟩,
    fun e => e ▸ ⟨fun s t h => (keeps_derived s.2 t.2).mp h, fun s t h => (keeps_derived s.2 t.2).mpr h⟩⟩

/-- `≤` between references to objects (02 §2.6.2 item 2), by the same two, with the same base and the same left out. -/
theorem below_determined : Determined
    (fun r : { t : Ty // ShapedTy H Δ t ∧ IsObject Δ t } → Shape H Δ → Prop =>
      (∀ s t, r s t → ∀ (W : World H Δ) v, W.Is s.1 v → W.Is t.1 v) ∧ ∀ s t, (∀ (W : World H Δ) v, W.Is s.1 v → W.Is t.1 v) → r s t) []
    (fun s t => Sub H Δ s.1 t.1) :=
  .plain fun _ => ⟨fun ⟨a, b⟩ => funext fun s => funext fun t => propext
      ⟨fun h => (below_derived s.2.1 t.2 s.2.2).mpr (a s t h), fun h => b s t ((below_derived s.2.1 t.2 s.2.2).mp h)⟩,
    fun e => e ▸ ⟨fun s t h => (below_derived s.2.1 t.2 s.2.2).mp h, fun s t h => (below_derived s.2.1 t.2 s.2.2).mpr h⟩⟩

/-- One type (02 §2.6.2 item 1): two types are one just where no world tells them apart. The base and what is left out are those of `⊑`. -/
theorem same_determined (wf : Shaped H) : Determined
    (fun r : Shape H Δ → Shape H Δ → Prop =>
      (∀ s t, r s t → ∀ (W : World H Δ) v, W.Is s.1 v ↔ W.Is t.1 v) ∧ ∀ s t, (∀ (W : World H Δ) v, W.Is s.1 v ↔ W.Is t.1 v) → r s t) []
    (fun s t => s.1 = t.1) :=
  .plain fun _ => ⟨fun ⟨a, b⟩ => two_ext fun s t => ⟨fun h => (same_derived wf s.2 t.2).mpr (a s t h), fun h => b s t ((same_derived wf s.2 t.2).mp h)⟩,
    fun e => e ▸ ⟨fun s t h => (same_derived wf s.2 t.2).mp h, fun s t h => (same_derived wf s.2 t.2).mpr h⟩⟩

theorem same_determined_met : ∃ p : Prop, p := ⟨_, same_determined (Δ := []) SpecAudit.shaped⟩
met same_determined by same_determined_met

/-! ## 03 §3.1.1 -/

/-- The assignments between two of the engine's own types that are taken: only those of GDScript (A1.2); one that makes one value of two
or another container only as a written exception (A4.1), and the exceptions on the list are two; and each other one of GDScript's (A1.2), but that
nothing is said of those that the engine is about to take away (A1.3). -/
def TableBase (gives : Question → String) (r : Types.Builtin → Types.Builtin → Prop) : Prop :=
  (∀ s t, r s t → s ≠ t ∧ Assigns gives s t) ∧
  (∀ s t, r s t → MakesOne gives s t ∨ Renews gives s t → (s, t) ∈ wholes ++ paths) ∧
  ∀ s t, s ≠ t → Assigns gives s t → (s, t) ∉ truths → ¬ (MakesOne gives s t ∨ Renews gives s t) → r s t

def tableRule (s t : Types.Builtin) : Prop := Types.Widens SpecAudit.H (.builtin s) (.builtin t)

theorem widens_apart {s t : Types.Builtin} (h : tableRule s t) : s ≠ t := by rintro rfl; cases h

theorem table_facts {gives} (takes : Takes gives) (loses : Loses gives) (copies : Copies gives) (bools : BoolKept gives) (keep : Kept gives) {s t : Types.Builtin} (ne : s ≠ t) :
    tableRule s t ↔ Assigns gives s t ∧ (s, t) ∉ truths ∧ (MakesOne gives s t ∨ Renews gives s t → (s, t) ∈ wholes ++ paths) := by
  refine (table_derived takes loses copies bools keep ne).trans (and_congr_right fun _ => and_congr ?_ ?_)
  · simp [truthsApart]
  · simp [rounds, tidies]

open Classical in
/-- Does the rule take the assignment? -/
noncomputable def takesPair (r : Types.Builtin → Types.Builtin → Prop) (p : Pair) : Bool := decide (r p.1 p.2)

theorem says_pairs {gives} {c : Choice Pair Bool (Exception gives)} {ps : List Pair} (h : c.taken = (ps.contains ·)) (o : c.other = fun _ => false)
    (r : Types.Builtin → Types.Builtin → Prop) : (Entry.mk c takesPair).Says r ↔ ∀ p ∈ ps, r p.1 p.2 := by
  simp only [Entry.Says, h, o, takesPair]
  constructor
  · intro k p m; simpa [m] using k p (by simp [m])
  · intro k p n
    have m : p ∈ ps := by simpa using n
    simpa [m] using k p m

theorem says_none {gives} {c : Choice Pair Bool (LosesNothing gives)} {ps : List Pair} (h : c.taken = fun _ => false) (o : c.other = (ps.contains ·))
    (r : Types.Builtin → Types.Builtin → Prop) : (Entry.mk c takesPair).Says r ↔ ∀ p ∈ ps, ¬ r p.1 p.2 := by
  simp only [Entry.Says, h, o, takesPair]
  constructor
  · intro k p m; simpa [m] using k p (by simp [m])
  · intro k p n
    have m : p ∈ ps := by simpa using n
    simpa [m] using k p m

/-- The table is determined by GDScript, principles A1.2 and A4.1, and three choices: whole numbers round, a text and a path become each other, and
a truth value becomes no number.

The base: `TableBase`, 3 lines, over `Assigns`, `MakesOne` and `Renews` (Convert.lean) and the answers of Godot. What the type leaves out:
what value comes, and whether one comes. It says which pairs are taken and no more. That the value is Godot's is 4.231. That a conversion
between two of the engine's own types never stops with an error is seen in those that were run (`Loses`, `Kept`), and no principle says it. -/
theorem table_determined {gives} (takes : Takes gives) (loses : Loses gives) (copies : Copies gives) (bools : BoolKept gives) (keep : Kept gives) :
    Determined (TableBase gives) [⟨rounds takes loses, takesPair⟩, ⟨tidies takes loses, takesPair⟩, ⟨truthsApart takes bools, takesPair⟩] tableRule := by
  have wholes_ (r) : (Entry.mk (rounds takes loses) takesPair).Says r ↔ ∀ p ∈ wholes, r p.1 p.2 := says_pairs rfl rfl r
  have paths_ (r) : (Entry.mk (tidies takes loses) takesPair).Says r ↔ ∀ p ∈ paths, r p.1 p.2 := says_pairs rfl rfl r
  have truths_ (r) : (Entry.mk (truthsApart takes bools) takesPair).Says r ↔ ∀ p ∈ truths, ¬ r p.1 p.2 := says_none rfl rfl r
  have facts {s t : Types.Builtin} (ne : s ≠ t) := table_facts takes loses copies bools keep (s := s) (t := t) ne
  have holds : TableBase gives tableRule := ⟨fun s t h => ⟨widens_apart h, ((facts (widens_apart h)).mp h).1⟩, fun s t h l => ((facts (widens_apart h)).mp h).2.2 l,
    fun s t ne a m n => (facts ne).mpr ⟨a, m, fun l => absurd l n⟩⟩
  have none_ : ∀ p ∈ truths, ¬ tableRule p.1 p.2 := fun p m h => ((facts (widens_apart h)).mp h).2.1 m
  have some_ : (∀ p ∈ wholes, tableRule p.1 p.2) ∧ ∀ p ∈ paths, tableRule p.1 p.2 := by
    constructor <;> intro p m <;> simp only [wholes, paths, List.mem_cons, List.not_mem_nil, or_false] at m
    · rcases m with rfl | rfl | rfl | rfl | rfl <;> constructor
    · rcases m with rfl | rfl <;> constructor
  have lossy {p : Pair} (m : p ∈ wholes ++ paths) : MakesOne gives p.1 p.2 := by
    have : ∀ p ∈ wholes ++ paths, p ∈ losses.map (·.types) ∧ p.1 ≠ .bool := by decide +kernel
    exact makes_one loses (this p m).1 (this p m).2
  -- Without one of the choices, the rule that leaves its assignments out meets the rest.
  have without (out keepIn : List Pair) (sub : ∀ p ∈ out, p ∈ wholes ++ paths) (apart : ∀ p ∈ keepIn, p ∉ out) (all : ∀ p ∈ keepIn, tableRule p.1 p.2)
      (one : ∃ p, p ∈ out ∧ tableRule p.1 p.2) :
      ∃ r, TableBase gives r ∧ ((∀ p ∈ keepIn, r p.1 p.2) ∧ ∀ p ∈ truths, ¬ r p.1 p.2) ∧ r ≠ tableRule := by
    refine ⟨fun s t => tableRule s t ∧ (s, t) ∉ out, ⟨fun s t h => holds.1 s t h.1, fun s t h => holds.2.1 s t h.1, fun s t ne a t' n => ⟨holds.2.2 s t ne a t' n, fun m => ?_⟩⟩,
      ⟨fun p m => ⟨all p m, apart p m⟩, fun p m h => none_ p m h.1⟩, fun e => ?_⟩
    · exact n (.inl (lossy (sub _ m)))
    · obtain ⟨p, m, h⟩ := one
      exact ((congrFun (congrFun e p.1) p.2).mpr h).2 m
  refine ⟨⟨holds, by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, wholes_, paths_, truths_]; exact ⟨some_.1, some_.2, none_⟩⟩, fun r b c => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, wholes_, paths_, truths_] at c
    refine two_ext fun s t => ⟨fun h => (facts (b.1 s t h).1).mpr ⟨(b.1 s t h).2, fun m => c.2.2 (s, t) m h, b.2.1 s t h⟩, fun h => ?_⟩
    by_cases l : MakesOne gives s t ∨ Renews gives s t
    · rcases List.mem_append.mp (holds.2.1 s t h l) with m | m
      · exact c.1 (s, t) m
      · exact c.2.1 (s, t) m
    · exact b.2.2 s t (widens_apart h) (holds.1 s t h).2 (fun m => none_ (s, t) m h) l
  · intro i l
    match i, l with
    | 0, _ =>
      obtain ⟨r, b, k, n⟩ := without wholes paths (fun _ => List.mem_append_left _) (by decide) some_.2 ⟨(.int, .float), by decide, .int⟩
      refine ⟨r, b, fun j e h ne => ?_, n⟩
      match j, h with
      | 0, _ => exact (ne rfl).elim
      | 1, h => cases h; exact (paths_ r).mpr k.1
      | 2, h => cases h; exact (truths_ r).mpr k.2
    | 1, _ =>
      obtain ⟨r, b, k, n⟩ := without paths wholes (fun _ => List.mem_append_right _) (by decide) some_.1 ⟨(.string, .nodePath), by decide, .toPath⟩
      refine ⟨r, b, fun j e h ne => ?_, n⟩
      match j, h with
      | 0, h => cases h; exact (wholes_ r).mpr k.1
      | 1, _ => exact (ne rfl).elim
      | 2, h => cases h; exact (truths_ r).mpr k.2
    | 2, _ =>
      -- Without the third, the rule that takes truth values as well meets the rest.
      have more {s t : Types.Builtin} (m : (s, t) ∈ truths) : Assigns gives s t ∧ ¬ (MakesOne gives s t ∨ Renews gives s t) :=
        (truthsApart takes bools).other_meets (s, t) (by simpa [truthsApart] using m)
      have two : ∀ p ∈ truths, p.1 ≠ p.2 := by decide
      refine ⟨fun s t => tableRule s t ∨ (s, t) ∈ truths, ⟨fun s t h => ?_, fun s t h l => ?_, fun s t ne a t' n => .inl (holds.2.2 s t ne a t' n)⟩,
        fun j e h ne => ?_, fun e => none_ (.bool, .int) (by decide) (cast (congrFun (congrFun e _) _) (.inr (by decide)))⟩
      · exact h.elim (holds.1 s t) fun m => ⟨two _ m, (more m).1⟩
      · exact h.elim (fun h => holds.2.1 s t h l) fun m => absurd l (more m).2
      · match j, h with
        | 0, h => cases h; exact (wholes_ _).mpr fun p m => .inl (some_.1 p m)
        | 1, h => cases h; exact (paths_ _).mpr fun p m => .inl (some_.2 p m)
        | 2, _ => exact (ne rfl).elim

/-- `X ⇒ X??…`: one function (03 §3.1.1 item 3), of all that give a value of the target.

The base: `Wrap.Same` and `Apart`, 3 lines. What the type leaves out: failure, reading and identity. A layer goes around a value without a look at
it, so there is nothing to fail or to read, and an option is no more than an option (A3.2). -/
theorem wrap_determined (m : Nat) : Determined (fun w : Wrap m => w.Same ∧ ∀ A, Apart (w A)) [] (fun _ a => full a m) :=
  .plain fun w => ⟨fun ⟨s, a⟩ => funext fun A => funext fun x => wrap_unique w s a A x, fun e => e ▸ wrap_meets m⟩

/-- `S? ⇒ T?` where `S ⇒ T`.

The base: `Inside.Same` and `Apart`, 4 lines. What the type leaves out: that the conversion inside can fail and reads whether a script is on its
object. `inside_failing` (Convert.lean) has that, and gives the same function: it fails where the conversion fails and with its error. That the
conversion runs once is not shown and not seen: it changes nothing and runs no code of anybody. -/
theorem inside_determined : Determined (fun u : Inside => u.Same ∧ ∀ A : Type, Apart (u A A id)) [] (fun _ _ f o => o.map f) :=
  .plain fun u => ⟨fun ⟨s, a⟩ => funext fun A => funext fun B => funext fun f => funext fun o => inside_unique u s a A B f o, fun e => e ▸ inside_meets⟩

/-- `Result` and `Settled`, side by side (03 §3.1.1 item 4).

The base: `Sides.Same`, 3 lines. What the type leaves out is the same as for a layer, and `sidesM` is the function with it. Its uniqueness with
failures is shown for a layer only. -/
theorem sides_determined : Determined Sides.Same [] (fun _ _ _ _ f g r => r.map f g) :=
  .plain fun u => ⟨fun s => funext fun A => funext fun B => funext fun E => funext fun F => funext fun f => funext fun g => funext fun r =>
    sides_unique u s A B E F f g r, fun e => e ▸ sides_meets⟩

/-- `T? ⇒ Variant?` for every `T` with a form in the `Variant` `V`, whose empty value is `nil`. -/
abbrev Nullable := ∀ T V : Type, V → (T → V) → Option T → Option V

def nullableRule : Nullable := fun _ _ _ form => stays form

/-- A value that is there goes in by its form, an empty one is empty or `NIL`, two values stay two (A4.1), and all is done the same for
every type, since the types are gone when the program runs. -/
def NullableBase (r : Nullable) : Prop :=
  (∀ T V nil form t, r T V nil form (some t) = some (form t)) ∧
  (∀ T V nil form, r T V nil form none = none ∨ r T V nil form none = some nil) ∧
  (∀ T V nil form, Apart form → (∀ t, form t ≠ nil) → Apart (r T V nil form)) ∧
  ∀ T T' V V' (f : T → T') (g : V → V') nil form form', (∀ t, form' (f t) = g (form t)) → ∀ o, (r T V nil form o).map g = r T' V' (g nil) form' (o.map f)

/-- What is empty stays empty. That is a choice: it could be `Some(NIL)`.

The base: `NullableBase`, 5 lines. What the type leaves out: that `form` can fail, as above for a layer; and a container has the same identity in the
`Variant` as outside of it (A4.1, A5.3). -/
theorem nullable_determined : Determined NullableBase [⟨layer_stays, fun r => r Nat (Option Nat) none some⟩] nullableRule := by
  have says (r : Nullable) : (Entry.mk (α := Nullable) layer_stays fun r => r Nat (Option Nat) none some).Says r → r Nat (Option Nat) none some none = none :=
    fun h => h none nofun
  refine ⟨⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => .inl rfl, fun T V nil form k _ a b h => ?_, fun _ _ _ _ _ _ _ _ _ e o => ?_⟩, ?_⟩, fun r b c => ?_, fun i l => ?_⟩
  · cases a <;> cases b <;> simp [nullableRule, stays] at h ⊢; exact k _ _ h
  · cases o <;> simp [nullableRule, stays, e]
  · simp only [List.mem_singleton, forall_eq]; exact fun _ _ => rfl
  · have at_ := says r (c _ (.head _))
    funext T V nil form o
    cases o with
    | some t => exact b.1 T V nil form t
    | none =>
      have one := b.2.2.2 Nat Unit (Option Nat) Unit (fun _ => ()) (fun _ => ()) none some (fun _ => ()) (fun _ => rfl) none
      have all := b.2.2.2 T Unit V Unit (fun _ => ()) (fun _ => ()) nil form (fun _ => ()) (fun _ => rfl) none
      rw [at_] at one
      have := all.trans one.symm
      cases e : r T V nil form none with
      | none => rfl
      | some v => rw [e] at this; cases this
  · obtain rfl : i = 0 := by simpa using l
    refine ⟨fun _ _ nil form => pressed nil form, ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => .inr rfl,
      fun T V nil form k n a b h => (nullable_crosses nil form k).mpr n _ _ (Option.some.inj h), fun _ _ _ _ _ _ _ _ _ e o => ?_⟩, fun j e h n => ?_, fun e => ?_⟩
    · cases o <;> simp [pressed, crosses, e]
    · match j, h with
      | 0, _ => exact (n rfl).elim
    · exact nomatch congrFun (congrFun (congrFun (congrFun (congrFun e Unit) Nat) 0) fun _ => 0) none

/-! ## 03 §3.1.3 -/

/-- Which two classes exclude each other: allowed is what some object can be (A2.3), and nothing else (A6.1).

The base: `OneObject` (Test.lean) and one line. What the type leaves out: time. An object can get another script, and the test asks for the one that it
was held with (03 §3.1.3 item 2, a choice in words). -/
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

/-- The type of `e as T`, where the test is allowed (03 §3.1.3, the table): `T` or `T?`.

The base: the three sentences here, over `World`. What the type leaves out: time, as for `⊑`. A script that is taken off its object changes what a test
finds and not the type that it gives (A3.2). -/
noncomputable def castRule (H : Hier) (Δ : Env) : Legal H Δ → Legal H Δ → Ty := by
  classical exact fun s t => if Keeps H Δ s.1 t.1 then t.1 else .option t.1

theorem cast_determined : Determined
    (fun r : Legal H Δ → Legal H Δ → Ty =>
      -- It says that a value may not be one, or says nothing of it.
      (∀ s t, r s t = t.1 ∨ r s t = .option t.1) ∧
      -- It promises a `T` only where every value is one (A6.1).
      (∀ s t, r s t = t.1 → ∀ (W : World H Δ) v, W.Is s.1 v → W.Is t.1 v) ∧
      -- And does so wherever that is certain (A2.3).
      ∀ s t, (∀ (W : World H Δ) v, W.Is s.1 v → W.Is t.1 v) → r s t = t.1) [] (castRule H Δ) := by
  have ne (t : Ty) : Types.TyN.option t ≠ t := fun e => by simpa using congrArg sizeOf e
  refine .plain fun r => ⟨fun ⟨a, b, c⟩ => two_eq fun s t => ?_, ?_⟩
  · unfold castRule
    split
    · rename_i k; exact c s t ((keeps_derived s.2 t.2).mp k)
    · rename_i k; exact (a s t).resolve_left fun e => k ((keeps_derived s.2 t.2).mpr (b s t e))
  · rintro rfl
    refine ⟨fun s t => ?_, fun s t e => ?_, fun s t h => ?_⟩ <;> unfold castRule at *
    · split <;> simp
    · split at e
      · rename_i k; exact (keeps_derived s.2 t.2).mp k
      · exact (ne _ e).elim
    · rw [ite_eq_left ((keeps_derived s.2 t.2).mpr h)]

/-- The text has this type, for every cast that it takes. -/
theorem cast_is_rule {s t : Legal H Δ} {r : Ty} (c : CastsTo H Δ s.1 t.1 r) : r = castRule H Δ s t := by
  unfold castRule
  cases c with
  | sure _ _ k => rw [ite_eq_left k]
  | tested g u _ =>
    refine (ite_eq_right fun k => ?_).symm
    rcases u with ⟨u, e⟩ | n
    · rw [e] at k; obtain ⟨v, e, _⟩ := option_left k; rw [e] at g; exact g
    · exact n k

theorem cast_is_rule_met : ∃ s t : Legal SpecAudit.H [], (.builtin .int : Ty) = castRule SpecAudit.H [] s t :=
  ⟨⟨.builtin .int, fun _ => .builtin _⟩, ⟨.builtin .int, fun _ => .builtin _⟩, cast_is_rule (.sure trivial (by simp) (.refl _))⟩
met cast_is_rule by cast_is_rule_met

end
end Basis
