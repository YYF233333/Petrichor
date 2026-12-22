import Migrate.Sound

/-
Every run of rounds ends (T5). The facts of each round may be anything: what
keeps the run finite is that a choice only moves up, from undecided through
ever higher classes to bare, and a class has finitely many above it.
-/

namespace Migrate
open Types

/-! ## A measure on choices -/

/-- Three numbers per slot, compared from the left. -/
abbrev Rank := Nat × Nat × Nat

def typeRank (H : Hier) (t : Ty) : Nat × Nat := (Ty.wraps t, H.height t)

def choiceRank (H : Hier) (k : Kind) : Choice → Rank
  | .undecided => (2, 0, 0)
  | .bare => (0, 0, 0)
  | .typed t =>
    (1, (k.parts.map fun p => (partOf t p).elim 0 Ty.wraps).sum,
      (k.parts.map fun p => (partOf t p).elim 0 H.height).sum)

def Rank.Lt (a b : Rank) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)

/-- The sum over all slots. -/
def total (f : Nat → Rank) : Nat → Rank
  | 0 => (0, 0, 0)
  | n + 1 => ((total f n).1 + (f n).1, (total f n).2.1 + (f n).2.1, (total f n).2.2 + (f n).2.2)

theorem total_le {f g : Nat → Rank} {n : Nat} (h : ∀ i < n, f i = g i ∨ Rank.Lt (f i) (g i)) :
    total f n = total g n ∨ Rank.Lt (total f n) (total g n) := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    have a := ih fun i l => h i (Nat.lt_succ_of_lt l)
    have b := h n (Nat.lt_succ_self n)
    simp only [Rank.Lt, total, Prod.ext_iff] at a b ⊢
    omega

theorem total_lt {f g : Nat → Rank} {n : Nat} (h : ∀ i < n, f i = g i ∨ Rank.Lt (f i) (g i))
    {i : Nat} (l : i < n) (s : Rank.Lt (f i) (g i)) : Rank.Lt (total f n) (total g n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have b := h n (Nat.lt_succ_self n)
    by_cases c : i = n
    · subst c
      have a := total_le fun j l => h j (Nat.lt_succ_of_lt l)
      simp only [Rank.Lt, total, Prod.ext_iff] at a b s ⊢
      omega
    · have a := ih (fun j l => h j (Nat.lt_succ_of_lt l)) (by omega)
      simp only [Rank.Lt, total, Prod.ext_iff] at a b ⊢
      omega

theorem Rank.wf : WellFounded Rank.Lt := by
  refine Subrelation.wf (r := Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) ?_
    (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ ⟨_, Nat.lt_wfRel.wf⟩)).wf
  intro a b h
  simp only [Prod.lex_def]
  exact h

/-! ## What a round leaves in order -/

/-- Choices as rounds make them: every type is a container of the slot's kind,
and its parts can be written. The first choices are so (`sane_start`), and a
round keeps it (`Round.goes_down`). -/
def Sane (H : Hier) (K : Array Kind) (σ : Choices) : Prop :=
  ∀ s k t, K[s]? = some k → σ s = .typed t →
    k.holds t = true ∧ ∀ p ∈ k.parts, ∃ u, partOf t p = some u ∧ Plain H u ∧ Writable H p u

theorem sane_start (H : Hier) (K : Array Kind) : Sane H K start := by
  intro s k t _ e; cases e

theorem Raise.sane {H : Hier} {F : Facts} {σ ρ : Choices} (r : Raise H F σ ρ) :
    Sane H F.kinds ρ := by
  intro s k t hk e
  have h := r s
  simp only [hk, e] at h
  refine ⟨by cases h; assumption, fun p m => ?_⟩
  obtain ⟨w, ew, hw, _⟩ := least h m
  refine ⟨w, ew, ?_, hw⟩
  cases h with
  | typed _ _ ps =>
    obtain ⟨w', e', j⟩ := ps p m
    cases ew.symm.trans e'
    exact j.2.1

/-- A part that moves up ranks lower. -/
theorem part_rank {H : Hier} (wf : Shaped H) {v w : Ty} (e : Has H [] .elem v)
    (h : Takes H w v) : v = w ∨ H.Lower w v := by
  rcases takes_cases e h with c | ⟨_, _, s⟩ | ⟨a, b, rfl, rfl, _, _, s⟩
  · exact .inl c
  · exact s.lower wf
  · rcases s.lower wf with rfl | l
    · exact .inl rfl
    · exact .inr l

theorem raise_rank {H : Hier} (wf : Shaped H) {F : Facts} {σ ρ : Choices}
    (sane : Sane H F.kinds σ) (r : Raise H F σ ρ) {s : Slot} {k : Kind}
    (hk : F.kinds[s]? = some k) :
    ρ s = σ s ∨ Rank.Lt (choiceRank H k (ρ s)) (choiceRank H k (σ s)) := by
  have h := r s
  simp only [hk] at h
  cases e : σ s with
  | undecided =>
    generalize ρ s = c at h
    cases h with
    | undecided => exact .inl rfl
    | _ => exact .inr (.inl (by simp [choiceRank]))
  | bare =>
    have b : Blocked H F σ s := .bare (.refl s) e
    exact .inl (h.unique wf (.blocked b))
  | typed t =>
    obtain ⟨ht, ps⟩ := sane s k t hk e
    have ev {p : Part} {u : Ty} (eu : partOf t p = some u) : Evidence F σ s p u :=
      .chosen (.refl s) e eu
    generalize ρ s = c at h
    cases h with
    | blocked | mixed => exact .inr (.inl (by simp [choiceRank]))
    | undecided _ m ne _ => obtain ⟨u, eu, _⟩ := ps _ m; exact absurd ⟨u, ev eu⟩ ne
    | @typed t' _ ht' ps' =>
      have step : ∀ p ∈ k.parts, ∃ u w, partOf t p = some u ∧ partOf t' p = some w ∧
          (u = w ∨ H.Lower w u) := fun p m => by
        obtain ⟨u, eu, hu⟩ := ps p m
        obtain ⟨w, ew, j⟩ := ps' p m
        exact ⟨u, w, eu, ew, part_rank wf hu.2.1 (j.2.2.1 u (ev eu))⟩
      rcases Classical.em (t' = t) with c | c
      · exact .inl (congrArg _ c)
      · refine .inr (.inr ⟨rfl, ?_⟩)
        have ne : ¬ ∀ p ∈ k.parts, partOf t' p = partOf t p := fun h => c (parts_ext ht' ht h)
        cases k with
        | array =>
          obtain ⟨u, w, eu, ew, l⟩ := step .elem (by simp [Kind.parts])
          have : u ≠ w := fun h => ne (by simp [Kind.parts, eu, ew, h])
          have l := l.resolve_left this
          simpa [choiceRank, Kind.parts, eu, ew, Hier.Lower] using l
        | dict =>
          obtain ⟨u, w, eu, ew, l⟩ := step .key (by simp [Kind.parts])
          obtain ⟨u', w', eu', ew', l'⟩ := step .val (by simp [Kind.parts])
          have n : ¬ (u = w ∧ u' = w') := fun h => ne (by simp [Kind.parts, eu, ew, eu', ew', h])
          simp only [choiceRank, Kind.parts, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, eu, ew, eu', ew', Option.elim]
          unfold Hier.Lower at l l'
          rcases l with rfl | l <;> rcases l' with rfl | l' <;> first | exact absurd ⟨rfl, rfl⟩ n | omega

/-! ## Rounds go down -/

def rankOf (H : Hier) (K : Array Kind) (σ : Choices) : Rank :=
  total (fun s => (K[s]?).elim (0, 0, 0) fun k => choiceRank H k (σ s)) K.size

theorem Round.goes_down {H : Hier} (wf : Shaped H) {F : Facts} {σ τ : Choices}
    (sane : Sane H F.kinds σ) (r : Round H F σ τ) :
    Rank.Lt (rankOf H F.kinds τ) (rankOf H F.kinds σ) ∧ Sane H F.kinds τ := by
  have down (h : ∀ s k, F.kinds[s]? = some k →
      τ s = σ s ∨ Rank.Lt (choiceRank H k (τ s)) (choiceRank H k (σ s)))
      (x : ∃ s k, F.kinds[s]? = some k ∧ τ s ≠ σ s) :
      Rank.Lt (rankOf H F.kinds τ) (rankOf H F.kinds σ) := by
    obtain ⟨s, k, hk, n⟩ := x
    refine total_lt (fun i l => ?_) (Array.getElem?_eq_some_iff.mp hk).1 (i := s) ?_
    · have e := Array.getElem?_eq_getElem l
      simp only [e, Option.elim]
      rcases h i _ e with c | c
      · exact .inl (by rw [c])
      · exact .inr c
    · simp only [hk, Option.elim]
      exact (h s k hk).resolve_left n
  have to_bare {P : Slot → Prop} (a : ∀ s, (P s → τ s = .bare) ∧ (¬ P s → τ s = σ s))
      (np : ∀ s, P s → s < F.kinds.size ∧ σ s ≠ .bare) (x : ∃ s, P s) :
      Rank.Lt (rankOf H F.kinds τ) (rankOf H F.kinds σ) ∧ Sane H F.kinds τ := by
    refine ⟨down (fun s k hk => ?_) ?_, fun s k t hk e => ?_⟩
    · rcases Classical.em (P s) with c | c
      · refine .inr (.inl ?_)
        rw [(a s).1 c]
        have := (np s c).2
        cases h : σ s <;> simp_all [choiceRank]
      · exact .inl ((a s).2 c)
    · obtain ⟨s, c⟩ := x
      exact ⟨s, _, Array.getElem?_eq_getElem (np s c).1, by rw [(a s).1 c]; exact (np s c).2.symm⟩
    · rcases Classical.em (P s) with c | c
      · rw [(a s).1 c] at e; cases e
      · rw [(a s).2 c] at e; exact sane s k t hk e
  cases r with
  | raise r n =>
    refine ⟨down (fun s k hk => raise_rank wf sane r hk) ?_, r.sane⟩
    refine Classical.byContradiction fun c => n (funext fun s => ?_)
    cases hk : F.kinds[s]? with
    | none => have := r s; simpa only [hk] using this
    | some k => exact Classical.byContradiction fun e => c ⟨s, k, hk, e⟩
  | clash _ x a =>
    refine to_bare a (fun s c => ⟨c.1, ?_⟩) x
    obtain ⟨t, _, e, _⟩ := c.2
    rw [e]; simp
  | settle _ _ x a => exact to_bare a (fun s c => ⟨c.1, by rw [c.2]; simp⟩) x

/-- **T5.** There is no endless run, whatever facts the rounds bring. -/
theorem ends {H : Hier} (wf : Shaped H) (K : Array Kind) (run : Nat → Choices)
    (first : run 0 = start) :
    ¬ ∀ i, ∃ F, F.kinds = K ∧ Round H F (run i) (run (i + 1)) := by
  intro h
  have sane : ∀ i, Sane H K (run i) := by
    intro i
    induction i with
    | zero => rw [first]; exact sane_start H K
    | succ i ih => obtain ⟨F, rfl, r⟩ := h i; exact (r.goes_down wf ih).2
  have lt i : Rank.Lt (rankOf H K (run (i + 1))) (rankOf H K (run i)) := by
    obtain ⟨F, rfl, r⟩ := h i
    exact (r.goes_down wf (sane i)).1
  have none : ∀ r, ∀ i, rankOf H K (run i) ≠ r := fun r => by
    induction r using Rank.wf.induction with
    | _ r ih => intro i e; exact ih _ (e ▸ lt i) (i + 1) rfl
  exact none _ 0 rfl

end Migrate
