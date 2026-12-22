import Migrate.Spec
import Types.Proof.Order

/-
What the delivered text has, and what a round never does. Everything here
follows from the relation `Round`, so it holds for any program that computes
it.
-/

namespace Migrate
open Types

/-! ## Evidence belongs to the container, not to the slot -/

theorem About.linked {F : Facts} {s t : Slot} {f : Fact} (h : About F s f) (l : Linked F s t) :
    About F t f := by
  obtain ⟨u, m, e, l'⟩ := h
  exact ⟨u, m, e, l'.trans l⟩

theorem Evidence.linked {F : Facts} {σ : Choices} {s t : Slot} {p : Part} {u : Ty}
    (h : Evidence F σ s p u) (l : Linked F s t) : Evidence F σ t p u := by
  cases h with
  | put a => exact .put (a.linked l)
  | held a e => exact .held (a.linked l) e
  | chosen l' e e' => exact .chosen (l'.trans l) e e'

theorem Use.about {F : Facts} {u : Use} (m : u ∈ F.uses) : About F u.slot u.fact :=
  ⟨u, m, rfl, .refl _⟩

/-! ## A round has one result -/

theorem Joins.unique {H : Hier} (wf : Shaped H) {S : Ty → Prop} {s t : Ty} (h : Joins H S s)
    (h' : Joins H S t) : s = t :=
  (h.2.2.2 t h'.2.1 h'.2.2.1).1.antisymm wf h.2.1.shaped h'.2.1.shaped
    (h'.2.2.2 s h.2.1 h.2.2.1).1

theorem parts_ext {k : Kind} {s t : Ty} (hs : k.holds s = true) (ht : k.holds t = true)
    (h : ∀ p ∈ k.parts, partOf s p = partOf t p) : s = t := by
  cases k <;> cases s <;> simp [Kind.holds] at hs <;> cases t <;> simp [Kind.holds] at ht <;>
    simp_all [Kind.parts, partOf]

theorem Raised.unique {H : Hier} (wf : Shaped H) {F : Facts} {σ : Choices} {s : Slot} {k : Kind}
    {c d : Choice} (h : Raised H F σ s k c) (h' : Raised H F σ s k d) : c = d := by
  cases h with
  | blocked b =>
    cases h' with
    | blocked | mixed => rfl
    | typed n | undecided n => exact absurd b n
  | mixed m e j =>
    cases h' with
    | blocked | mixed => rfl
    | typed _ _ ps => obtain ⟨u, _, j'⟩ := ps _ m; exact absurd ⟨u, j'⟩ j
    | undecided _ _ _ js => exact absurd (js _ m e) j
  | typed n ht ps =>
    cases h' with
    | blocked b => exact absurd b n
    | mixed m _ j => obtain ⟨u, _, j'⟩ := ps _ m; exact absurd ⟨u, j'⟩ j
    | typed _ ht' ps' =>
      refine congrArg Choice.typed (parts_ext ht ht' fun p m => ?_)
      obtain ⟨u, e, j⟩ := ps p m
      obtain ⟨u', e', j'⟩ := ps' p m
      rw [e, e', j.unique wf j']
    | undecided _ m ne _ => obtain ⟨_, _, j⟩ := ps _ m; exact absurd j.1 ne
  | undecided n m ne js =>
    cases h' with
    | blocked b => exact absurd b n
    | mixed m' e' j' => exact absurd (js _ m' e') j'
    | typed _ _ ps => obtain ⟨_, _, j⟩ := ps _ m; exact absurd j.1 ne
    | undecided => rfl

theorem Raise.unique {H : Hier} (wf : Shaped H) {F : Facts} {σ ρ ρ' : Choices}
    (h : Raise H F σ ρ) (h' : Raise H F σ ρ') : ρ = ρ' := by
  funext s
  have a := h s
  have b := h' s
  cases e : F.kinds[s]? with
  | none => simp only [e] at a b; rw [a, b]
  | some k => simp only [e] at a b; exact a.unique wf b

/-- A round has at most one result, so it does not depend on the order in which
files are read or facts are listed: `Round` only asks which facts there
are. -/
theorem Round.unique {H : Hier} (wf : Shaped H) {F : Facts} {σ τ τ' : Choices}
    (h : Round H F σ τ) (h' : Round H F σ τ') : τ = τ' := by
  have by_cases_on {P : Slot → Prop} {τ τ' : Choices}
      (a : ∀ s, (P s → τ s = .bare) ∧ (¬ P s → τ s = σ s))
      (b : ∀ s, (P s → τ' s = .bare) ∧ (¬ P s → τ' s = σ s)) : τ = τ' := by
    funext s
    rcases Classical.em (P s) with c | c
    · rw [(a s).1 c, (b s).1 c]
    · rw [(a s).2 c, (b s).2 c]
  cases h with
  | raise r n =>
    cases h' with
    | raise r' _ => exact r.unique wf r'
    | clash r' | settle r' => exact absurd (r.unique wf r') n
  | clash r c a =>
    cases h' with
    | raise r' n => exact absurd (r'.unique wf r) n
    | clash _ _ b => exact by_cases_on a b
    | settle _ c' => exact absurd c c'
  | settle r c _ a =>
    cases h' with
    | raise r' n => exact absurd (r'.unique wf r) n
    | clash _ c' => exact absurd c' c
    | settle _ _ _ b => exact by_cases_on a b

/-- A round applies exactly when the run is not over. -/
theorem Done.no_round {H : Hier} (wf : Shaped H) {F : Facts} {σ τ : Choices} (d : Done H F σ) :
    ¬ Round H F σ τ := by
  intro r
  cases r with
  | raise r n => exact n (r.unique wf d.raised)
  | clash _ x => obtain ⟨s, l, c⟩ := x; exact d.clash s l c
  | settle _ _ x => obtain ⟨s, l, u⟩ := x; exact d.decided s l u

theorem round_or_done {H : Hier} {F : Facts} {σ ρ : Choices} (r : Raise H F σ ρ) :
    (∃ τ, Round H F σ τ) ∨ Done H F σ := by
  by_cases n : ρ = σ
  · subst n
    by_cases c : ∃ s, s < F.kinds.size ∧ Clash F ρ s
    · exact .inl ⟨fun s => open Classical in if s < F.kinds.size ∧ Clash F ρ s then .bare else ρ s,
        .clash r c fun s => ⟨fun h => by simp [h], fun h => by simp [h]⟩⟩
    · by_cases u : ∃ s, s < F.kinds.size ∧ ρ s = .undecided
      · exact .inl ⟨fun s => if s < F.kinds.size ∧ ρ s = .undecided then .bare else ρ s,
          .settle r c u fun s => ⟨fun h => by simp [h], fun h => by simp [h]⟩⟩
      · exact .inr ⟨r, fun s l h => c ⟨s, l, h⟩, fun s l h => u ⟨s, l, h⟩⟩
  · exact .inl ⟨ρ, .raise r n⟩

/-! ## The delivered text (T1) -/

/-- Two slots with one container have one type. -/
theorem linked_choice {H : Hier} (wf : Shaped H) {F : Facts} {σ : Choices} (d : Done H F σ)
    {s s' : Slot} {k : Kind} (hs : F.kinds[s]? = some k) (hs' : F.kinds[s']? = some k)
    (l : Linked F s s') {t : Ty} (e : σ s = .typed t) : σ s' = .typed t := by
  have r := d.raised s
  have r' := d.raised s'
  simp only [hs, hs', e] at r r'
  have size {s : Slot} (h : F.kinds[s]? = some k) : s < F.kinds.size :=
    (Array.getElem?_eq_some_iff.mp h).1
  cases r with
  | typed nb ht ps =>
    generalize e' : σ s' = c at r'
    cases r' with
    | blocked | mixed => exact absurd (.bare l.symm e') nb
    | undecided => exact absurd e' (d.decided s' (size hs'))
    | typed _ ht' ps' =>
      refine congrArg Choice.typed (parts_ext ht' ht fun p m => ?_)
      obtain ⟨u, eu, j⟩ := ps p m
      obtain ⟨u', eu', j'⟩ := ps' p m
      have same : Evidence F σ s p = Evidence F σ s' p := by
        funext v; exact propext ⟨(·.linked l), (·.linked l.symm)⟩
      have j₂ : Joins H (Evidence F σ s' p) u := same ▸ j
      rw [eu, eu', j₂.unique wf j']

/-- **T1.** In the delivered text, everything recorded about a typed variable
agrees with its type: each value goes in unchanged, each other holder of the
container has the same type, the container is handed to no place without a
type, and nothing was left open. -/
theorem delivered {H : Hier} (wf : Shaped H) {F : Facts} (wF : WfFacts H F) {σ : Choices}
    (d : Done H F σ) {u : Use} (m : u ∈ F.uses) {t : Ty} (e : σ u.slot = .typed t) :
    match u.fact with
    | .put p v => ∃ w, partOf t p = some w ∧ Takes H w v
    | .held v => v = t
    | .same s => σ s = .typed t
    | .escapes | .open_ => False := by
  obtain ⟨k, hk, wu⟩ := wF u m
  have l : u.slot < F.kinds.size := (Array.getElem?_eq_some_iff.mp hk).1
  have r := d.raised u.slot
  simp only [hk, e] at r
  cases r with
  | typed nb _ parts =>
    have a := Use.about m
    generalize ef : u.fact = f at a wu
    cases f with
    | put p v =>
      obtain ⟨w, ew, j⟩ := parts p wu.1
      exact ⟨w, ew, j.2.2.1 v (.put a)⟩
    | held v => exact Classical.byContradiction fun n => d.clash _ l ⟨t, v, e, a, n⟩
    | same s => exact linked_choice wf d hk wu (.same m ef) e
    | escapes => exact nb (.escapes a)
    | open_ => exact nb (.open_ a fun s' l' => d.decided s' l')

/-! ## Least, and no needless fallback (T2, T3) -/

/-- A writable type that another one takes is that type, or both are objects,
or both are nullable objects. -/
theorem takes_cases {H : Hier} {v w : Ty} (e : Has H [] .elem v) (h : Takes H w v) :
    v = w ∨ (IsObject [] v ∧ IsObject [] w ∧ Sub H [] v w) ∨
      ∃ a b, v = .option a ∧ w = .option b ∧ IsObject [] a ∧ IsObject [] b ∧ Sub H [] a b := by
  obtain ⟨k, f⟩ := h
  cases k with
  | sub s =>
    rcases s.head with c | o
    · exact .inl c
    · rcases s.tail with c | o'
      · exact .inl c
      · exact .inr (.inl ⟨o, o', s⟩)
  | option k =>
    have o := (has_part (Q := .object) e rfl (.head _)).object
    have s := k.sub_of_object' o
    rcases s.tail with rfl | o'
    · exact .inl rfl
    · exact .inr (.inr ⟨_, _, rfl, rfl, o, o', s⟩)
  | func => exact .inl (f rfl)
  | _ => exact absurd e (not_has_no rfl)

theorem writable_object {H : Hier} {p : Part} {t : Ty} (o : IsObject [] t) : Writable H p t :=
  ⟨o.has (by simp), by rintro rfl; exact o, fun _ => o.has (by simp)⟩

theorem writable_nullable {H : Hier} {p : Part} {t : Ty} (o : IsObject [] t) :
    Writable H p (.option t) := by
  have h : Has H [] .object t := o.has (by simp)
  exact ⟨has_one (by simp) rfl h, by simp, fun _ => has_one (by simp) rfl h⟩

theorem Joins.writable {H : Hier} {S : Ty → Prop} {p : Part} {t : Ty} (j : Joins H S t)
    (h : ∀ v, S v → Writable H p v) : Writable H p t := by
  obtain ⟨v, m⟩ := j.1
  rcases takes_cases (h v m).1 (j.2.2.1 v m) with rfl | ⟨_, o, _⟩ | ⟨_, _, _, rfl, _, o, _⟩
  · exact h _ m
  · exact writable_object o
  · exact writable_nullable o

/-- **T2.** Each part of a chosen type can be written in the sources, and it is
the least one: any other type that takes every value that goes in also takes
it. -/
theorem least {H : Hier} {F : Facts} {σ : Choices} {s : Slot} {k : Kind} {t : Ty}
    (r : Raised H F σ s k (.typed t)) {p : Part} (m : p ∈ k.parts) :
    ∃ w, partOf t p = some w ∧ Writable H p w ∧
      ∀ u, Plain H u → (∀ v, Evidence F σ s p v → Takes H u v) → Takes H u w := by
  cases r with
  | typed n _ ps =>
    obtain ⟨w, e, j⟩ := ps p m
    exact ⟨w, e, j.writable fun v h => Classical.byContradiction fun c => n (.value h c), j.2.2.2⟩

/-- **T3.** A slot that a round makes bare has a reason: its container escapes
or holds a value whose type cannot be written; or no type takes all that goes
in at one place; or the container is also held as another type; or nothing is
known to go in at some place although nothing changes any more. -/
theorem bare_reason {H : Hier} {F : Facts} {σ τ : Choices} (r : Round H F σ τ) {s : Slot}
    {k : Kind} (hk : F.kinds[s]? = some k) (b : τ s = .bare) (n : σ s ≠ .bare) :
    Blocked H F σ s ∨
    (∃ p ∈ k.parts, (∃ t, Evidence F σ s p t) ∧ ¬ ∃ t, Joins H (Evidence F σ s p) t) ∨
    (Raise H F σ σ ∧ Clash F σ s) ∨
    (Raise H F σ σ ∧ ∃ p ∈ k.parts, ¬ ∃ t, Evidence F σ s p t) := by
  have of_raise {ρ : Choices} (h : Raise H F σ ρ) (b : ρ s = .bare) :
      Blocked H F σ s ∨
      ∃ p ∈ k.parts, (∃ t, Evidence F σ s p t) ∧ ¬ ∃ t, Joins H (Evidence F σ s p) t := by
    have h := h s
    simp only [hk, b] at h
    cases h with
    | blocked h => exact .inl h
    | mixed m e j => exact .inr ⟨_, m, e, j⟩
  cases r with
  | raise h _ => rcases of_raise h b with h | h; exact .inl h; exact .inr (.inl h)
  | clash h _ a =>
    rcases Classical.em (s < F.kinds.size ∧ Clash F σ s) with c | c
    · exact .inr (.inr (.inl ⟨h, c.2⟩))
    · exact absurd ((a s).2 c ▸ b) n
  | settle h _ _ a =>
    rcases Classical.em (s < F.kinds.size ∧ σ s = .undecided) with c | c
    · have h' := h s
      simp only [hk, c.2] at h'
      cases h' with
      | undecided _ m ne _ => exact .inr (.inr (.inr ⟨h, _, m, ne⟩))
    · exact absurd ((a s).2 c ▸ b) n

end Migrate
