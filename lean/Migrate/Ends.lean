import Migrate.Sound

/-
Every run of rounds ends (T5). The facts of each round may be anything: what
keeps the run finite is that a choice only moves up, and has finitely many
above it.
-/

namespace Migrate
open Types

/-! ## A measure on types and choices -/

/-- Numbers compared from the left. -/
@[ext] structure Rank where
  a : Nat := 0
  b : Nat := 0
  c : Nat := 0
  d : Nat := 0
  e : Nat := 0

def Rank.add (x y : Rank) : Rank := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d, x.e + y.e⟩

def Rank.Lt (x y : Rank) : Prop :=
  x.a < y.a ∨ x.a = y.a ∧ (x.b < y.b ∨ x.b = y.b ∧ (x.c < y.c ∨ x.c = y.c ∧
    (x.d < y.d ∨ x.d = y.d ∧ x.e < y.e)))

def Rank.Le (x y : Rank) : Prop := x = y ∨ x.Lt y

theorem Rank.add_le {x y x' y' : Rank} (h : x.Le x') (h' : y.Le y') : (x.add y).Le (x'.add y') := by
  simp only [Rank.Le, Rank.Lt, Rank.add, Rank.ext_iff] at h h' ⊢
  omega

/-- A sum of two goes down with either, unless both stay. -/
theorem Rank.add_step {α β : Type} {a a' : α} {b b' : β} {x x' y y' : Rank}
    (h : a = a' ∧ x' = x ∨ x'.Lt x) (h' : b = b' ∧ y' = y ∨ y'.Lt y) :
    a = a' ∧ b = b' ∧ x'.add y' = x.add y ∨ (x'.add y').Lt (x.add y) := by
  rcases h with ⟨rfl, rfl⟩ | h <;> rcases h' with ⟨rfl, rfl⟩ | h'
  · exact .inl ⟨rfl, rfl, rfl⟩
  all_goals
    right
    simp only [Rank.Lt, Rank.add] at *
    omega

theorem Rank.add_left {z x y : Rank} (h : x.Lt y) : (z.add x).Lt (z.add y) := by
  simp only [Rank.Lt, Rank.add] at *
  omega

theorem Rank.wf : WellFounded Rank.Lt := by
  have n := (⟨_, Nat.lt_wfRel.wf⟩ : WellFoundedRelation Nat)
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·)
    (Prod.Lex (· < ·) (· < ·))))) fun r : Rank => (r.a, r.b, r.c, r.d, r.e)) ?_
    (InvImage.wf _ (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩
      (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ ⟨_, Nat.lt_wfRel.wf⟩)))).wf)
  intro x y h
  simp only [InvImage, Prod.lex_def]
  exact h

mutual
/-- Of a type: `b` counts typed containers and functions with a signature, `c` objects that are not nullable,
`d` and `e` say how far the classes in it lie from the top. -/
def weigh (H : Hier) : Ty → Rank
  | .array t => .add { b := 1 } (weigh H t)
  | .dict s t => .add { b := 1 } (.add (weigh H s) (weigh H t))
  | .task t | .settled t => weigh H t
  | .option t => weighOption H t
  | .result s t => .add (weigh H s) (weigh H t)
  | .func _ ps qs _ t => .add { b := 1 } (.add (weighs H ps) (.add (weighs H qs) (weigh H t)))
  | t@(.cls ..) | t@(.iface ..) | t@(.packedScene _) =>
    { c := 1, d := Ty.wraps t, e := H.height t }
  | _ => {}

def weighOption (H : Hier) : Ty → Rank
  | t@(.cls ..) | t@(.iface ..) | t@(.packedScene _) =>
    { d := Ty.wraps t, e := H.height t }
  | t => weigh H t

def weighs (H : Hier) : List Ty → Rank
  | [] => {}
  | t :: ts => .add (weigh H t) (weighs H ts)
end

/-- An object that is not nullable, by its form. -/
theorem weigh_object {H : Hier} {t : Ty} (o : IsObject [] t) :
    weigh H t = { c := 1, d := Ty.wraps t, e := H.height t } ∧
      weighOption H t = { d := Ty.wraps t, e := H.height t } := by
  cases t <;> first | exact o.elim | (simp [weigh, weighOption]; done) | (obtain ⟨_, h, _⟩ := o; cases h)

theorem weigh_option {H : Hier} {t : Ty} (o : ¬ IsObject [] t) : weighOption H t = weigh H t := by
  cases t <;> first | exact absurd trivial o | simp [weighOption]

theorem sub_rank {H : Hier} (wf : Shaped H) {s t : Ty} (h : Sub H [] s t) :
    s = t ∨ (IsObject [] s ∧ IsObject [] t ∧ H.Lower t s) := by
  rcases h.lower wf with e | l
  · exact .inl e
  · rcases h.head with e | o
    · exact .inl e
    · rcases h.tail with e | o'
      · exact .inl e
      · exact .inr ⟨o, o', l⟩

theorem le_of_lower {H : Hier} {s t : Ty} (l : H.Lower t s) (c c' : Nat) (h : c ≤ c') :
    Rank.Lt { c := c, d := Ty.wraps t, e := H.height t }
      { c := c', d := Ty.wraps s, e := H.height s } := by
  unfold Hier.Lower at l
  simp [Rank.Lt]
  omega

theorem Grows.object {H : Hier} {s t : Ty} (h : Grows H s t) (o : IsObject [] t) :
    IsObject [] s := by
  cases h with
  | sub h => exact h.head.elim (fun e => e ▸ o) id
  | @bare k => cases k <;> exact o.elim
  | _ => exact o.elim

theorem weighs_le {H : Hier} : ∀ {ps qs : List Ty}, ps.length = qs.length →
    (∀ x ∈ ps.zip qs, x.1 = x.2 ∨ (weigh H x.2).Lt (weigh H x.1)) →
    ps = qs ∨ (weighs H qs).Lt (weighs H ps)
  | [], [], _, _ => .inl rfl
  | p :: ps, q :: qs, l, h => by
    have a := h (p, q) (.head _)
    have b := weighs_le (ps := ps) (qs := qs) (by simpa using l) fun x m => h x (.tail _ m)
    simp only at a
    rcases Rank.add_step (a.imp_left fun e => ⟨e, e ▸ rfl⟩) (b.imp_left fun e => ⟨e, e ▸ rfl⟩) with
      ⟨rfl, rfl, _⟩ | c
    · exact .inl rfl
    · exact .inr (by simpa only [weighs] using c)

/-- A type that takes the place of another weighs less. -/
theorem Grows.weigh {H : Hier} (wf : Shaped H) {s t : Ty} (h : Grows H s t) :
    s = t ∨ (weigh H t).Lt (weigh H s) := by
  induction h with
  | sub h =>
    rcases sub_rank wf h with e | ⟨o, o', l⟩
    · exact .inl e
    · right
      rw [(weigh_object o).1, (weigh_object o').1]
      exact le_of_lower l 1 1 (Nat.le_refl _)
  | @nullable s t o h =>
    right
    have o' : IsObject [] t := h.tail.elim (fun e => e ▸ o) id
    simp only [Migrate.weigh]
    rw [(weigh_object o).1, (weigh_object o').2]
    simp [Rank.Lt]
  | @bare k s h =>
    right
    cases k <;> cases s <;> simp [Kind.holds] at h <;> simp [Migrate.weigh, Kind.bare, Rank.Lt, Rank.add] <;> omega
  | callable => right; simp [Migrate.weigh, Rank.Lt, Rank.add]; omega
  | @option s t g os ih =>
    rcases ih with e | l
    · exact .inl (congrArg _ e)
    right
    simp only [Migrate.weigh]
    by_cases o : IsObject [] s
    · have o' := os o
      rw [(weigh_object o).1, (weigh_object o').1] at l
      rw [(weigh_object o).2, (weigh_object o').2]
      simpa [Rank.Lt] using l
    · rwa [weigh_option o, weigh_option fun o' => o (g.object o')]
  | array _ ih =>
    refine ih.imp (congrArg _) fun l => ?_
    simpa only [Migrate.weigh] using Rank.add_left l
  | task _ ih | settled _ ih =>
    refine ih.imp (congrArg _) fun l => ?_
    simpa only [Migrate.weigh] using l
  | dict _ _ h h' =>
    rcases Rank.add_step (h.imp_left fun e => ⟨e, e ▸ rfl⟩) (h'.imp_left fun e => ⟨e, e ▸ rfl⟩) with
      ⟨rfl, rfl, _⟩ | c
    · exact .inl rfl
    · exact .inr (by simpa only [Migrate.weigh] using Rank.add_left c)
  | result _ _ h h' =>
    rcases Rank.add_step (h.imp_left fun e => ⟨e, e ▸ rfl⟩) (h'.imp_left fun e => ⟨e, e ▸ rfl⟩) with
      ⟨rfl, rfl, _⟩ | c
    · exact .inl rfl
    · exact .inr (by simpa only [Migrate.weigh] using c)
  | func l _ l' _ _ h h' h'' =>
    have b := Rank.add_step ((weighs_le l' h').imp_left fun e => ⟨e, e ▸ rfl⟩)
      (h''.imp_left fun e => ⟨e, e ▸ rfl⟩)
    rename_i ps ps' qs qs' r t t' _ _ _
    rcases Rank.add_step (a := ps) (a' := ps') (b := (qs, t)) (b' := (qs', t'))
      ((weighs_le l h).imp_left fun e => ⟨e, e ▸ rfl⟩)
      (b.imp_left fun e => ⟨by rw [e.1, e.2.1], e.2.2⟩) with ⟨rfl, e, _⟩ | c
    · cases e; exact .inl rfl
    · exact .inr (by simpa only [Migrate.weigh] using Rank.add_left c)

/-! ## Rounds go down -/

/-- `a` says how far the choice is from `Variant`. -/
def choiceRank (H : Hier) : Choice → Rank
  | .undecided => { a := 2 }
  | .typed t => .add { a := 1 } (weigh H t)
  | .variant => {}

theorem weigh_a (H : Hier) (t : Ty) : (weigh H t).a = 0 := by
  induction t using TyN.rec (motive_2 := fun ts => (weighs H ts).a = 0) (motive_3 := fun _ => True) with
  | option t ih =>
    simp only [weigh]
    cases t <;> simp_all [weighOption, weigh, Rank.add]
  | _ => first | trivial | simp_all [weigh, weighs, Rank.add]

/-- The sum over all slots. -/
def total (f : Nat → Rank) : Nat → Rank
  | 0 => {}
  | n + 1 => (total f n).add (f n)

theorem total_le {f g : Nat → Rank} {n : Nat} (h : ∀ i < n, (f i).Le (g i)) :
    (total f n).Le (total g n) := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih => exact Rank.add_le (ih fun i l => h i (Nat.lt_succ_of_lt l)) (h n (Nat.lt_succ_self n))

theorem total_lt {f g : Nat → Rank} {n : Nat} (h : ∀ i < n, (f i).Le (g i)) {i : Nat} (l : i < n)
    (s : (f i).Lt (g i)) : (total f n).Lt (total g n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have b := h n (Nat.lt_succ_self n)
    by_cases c : i = n
    · subst c
      have a := total_le fun j l => h j (Nat.lt_succ_of_lt l)
      simp only [Rank.Le, Rank.Lt, total, Rank.add, Rank.ext_iff] at a b s ⊢
      omega
    · have a := ih (fun j l => h j (Nat.lt_succ_of_lt l)) (by omega)
      simp only [Rank.Le, Rank.Lt, total, Rank.add, Rank.ext_iff] at a b ⊢
      omega

variable {P : Type} {H : Hier} {F : Facts P} {σ : Choices}

theorem typed_rank (wf : Shaped H) {u t : Ty} (g : Grows H u t) :
    Choice.typed t = .typed u ∨ (choiceRank H (.typed t)).Lt (choiceRank H (.typed u)) := by
  rcases g.weigh wf with rfl | l
  · exact .inl rfl
  · right
    simp only [choiceRank, Rank.Lt, Rank.add] at l ⊢
    omega

theorem below_undecided {c : Choice} (n : c ≠ .undecided) :
    (choiceRank H c).Lt (choiceRank H .undecided) := by
  cases c with
  | undecided => exact absurd rfl n
  | variant => simp [choiceRank, Rank.Lt]
  | typed t => simp [choiceRank, Rank.Lt, Rank.add, weigh_a]

theorem variant_below {c : Choice} (n : c ≠ .variant) :
    (choiceRank H .variant).Lt (choiceRank H c) := by
  cases c with
  | variant => exact absurd rfl n
  | undecided => simp [choiceRank, Rank.Lt]
  | typed t => simp [choiceRank, Rank.Lt, Rank.add, weigh_a]

theorem Falls.rank (wf : Shaped H) {s : Slot} {c : Choice} (n : σ s ≠ .variant)
    (h : Falls H F σ s c) : c = σ s ∨ (choiceRank H c).Lt (choiceRank H (σ s)) := by
  cases h with
  | variant => exact .inr (variant_below n)
  | bare _ g =>
    cases e : σ s with
    | variant => exact absurd e n
    | undecided => exact .inr (below_undecided (by simp))
    | typed u => exact typed_rank wf (g u e)

theorem Raised.rank (wf : Shaped H) {s : Slot} {c : Choice} (h : Raised H F σ s c) :
    c = σ s ∨ (choiceRank H c).Lt (choiceRank H (σ s)) := by
  cases h with
  | stays e => exact .inl e.symm
  | none n _ => exact .inr (variant_below n)
  | undecided e _ => exact .inl e.symm
  | turned e _ _ f => exact f.rank wf (by rw [e]; simp)
  | @typed t n _ g =>
    cases e : σ s with
    | variant => exact absurd e n
    | undecided => exact .inr (below_undecided (by simp))
    | typed u => exact typed_rank wf (g u e)

/-- A clash is about a typed container, which does not stay as it is. -/
theorem Clash.falls {s : Slot} {c : Choice} (h : Clash H F σ s) (f : Falls H F σ s c) :
    σ s ≠ .variant ∧ c ≠ σ s := by
  have go {k : Kind} {t : Ty} (e : σ s = .typed t) (h : k.holds t = true) :
      σ s ≠ .variant ∧ c ≠ σ s := by
    refine ⟨by rw [e]; simp, ?_⟩
    rw [e]
    cases f with
    | variant => simp
    | bare => rintro ⟨⟩; rw [Kind.not_holds_bare] at h; cases h
  cases h with
  | held e _ h => exact go e h
  | @put t w p v e _ np ew =>
    cases t <;> cases p <;> first | exact absurd rfl np | cases ew
    · exact go (k := .array) e rfl
    · exact go (k := .dict) e rfl
    · exact go (k := .dict) e rfl

def rankOf (H : Hier) (σ : Choices) (n : Nat) : Rank := total (fun s => choiceRank H (σ s)) n

theorem Round.goes_down (wf : Shaped H) {τ : Choices} (r : Round H F σ τ) :
    (rankOf H τ F.size).Lt (rankOf H σ F.size) := by
  have down (h : ∀ s < F.size, τ s = σ s ∨ (choiceRank H (τ s)).Lt (choiceRank H (σ s)))
      (x : ∃ s < F.size, τ s ≠ σ s) : (rankOf H τ F.size).Lt (rankOf H σ F.size) := by
    obtain ⟨s, l, n⟩ := x
    exact total_lt (fun i l => (h i l).imp (congrArg _) id) l ((h s l).resolve_left n)
  have falls {Q : Slot → Prop} (a : ∀ s, (Q s → Falls H F σ s (τ s)) ∧ (¬ Q s → τ s = σ s))
      (q : ∀ s, Q s → s < F.size ∧ σ s ≠ .variant ∧ ∀ c, Falls H F σ s c → c ≠ σ s)
      (x : ∃ s, Q s) : (rankOf H τ F.size).Lt (rankOf H σ F.size) := by
    refine down (fun s _ => ?_) ?_
    · rcases Classical.em (Q s) with c | c
      · exact ((a s).1 c).rank wf (q s c).2.1
      · exact .inl ((a s).2 c)
    · obtain ⟨s, c⟩ := x; exact ⟨s, (q s c).1, (q s c).2.2 _ ((a s).1 c)⟩
  cases r with
  | raise r n =>
    refine down (fun s l => ((r s).1 l).rank wf) (Classical.byContradiction fun c => n ?_)
    funext s
    by_cases l : s < F.size
    · exact Classical.byContradiction fun e => c ⟨s, l, e⟩
    · exact (r s).2 l
  | clash _ x a =>
    refine falls a (fun s c => ⟨c.1, ?_, fun d f => (c.2.falls f).2⟩) x
    obtain ⟨d, f⟩ := Falls.total H F σ s
    exact (c.2.falls f).1
  | settle _ _ x a =>
    refine falls a (fun s c => ⟨c.1, by rw [c.2]; simp, fun d f => ?_⟩) ?_
    · rw [c.2]; cases f <;> simp
    · exact Classical.byContradiction fun n => x fun s l e => n ⟨s, l, e⟩

/-- **T5.** There is no endless run, whatever facts the rounds bring. -/
theorem ends (wf : Shaped H) (n : Nat) (run : Nat → Choices) :
    ¬ ∀ i, ∃ F : Facts P, F.size = n ∧ Round H F (run i) (run (i + 1)) := by
  intro h
  have lt i : (rankOf H (run (i + 1)) n).Lt (rankOf H (run i) n) := by
    obtain ⟨F, rfl, r⟩ := h i
    exact r.goes_down wf
  have none : ∀ r, ∀ i, rankOf H (run i) n ≠ r := fun r => by
    induction r using Rank.wf.induction with
    | _ r ih => intro i e; exact ih _ (e ▸ lt i) (i + 1) rfl
  exact none _ 0 rfl

/-! ## What a round may take for granted -/

/-- Choices as rounds make them: the types are plain. The first choices are so,
and a round keeps it. -/
def Sane (H : Hier) (σ : Choices) : Prop := ∀ s t, σ s = .typed t → Plain H t

theorem sane_start (H : Hier) : Sane H start := by
  intro s t e; cases e

theorem plain_bare (H : Hier) (k : Kind) : Plain H k.bare := by
  constructor
  · cases k <;> exact .builtin _
  · intro i as o; cases k <;> cases o with | child m _ => cases m

theorem Round.sane {τ : Choices} (r : Round H F σ τ) (h : Sane H σ) : Sane H τ := by
  have fall {s : Slot} {t : Ty} (f : Falls H F σ s (.typed t)) : Plain H t := by
    cases f with | bare => exact plain_bare H _
  have on {Q : Slot → Prop} (a : ∀ s, (Q s → Falls H F σ s (τ s)) ∧ (¬ Q s → τ s = σ s)) :
      Sane H τ := fun s t e => by
    rcases Classical.em (Q s) with c | c
    · exact fall (e ▸ (a s).1 c)
    · exact h s t (e ▸ ((a s).2 c).symm)
  cases r with
  | raise r _ =>
    intro s t e
    by_cases l : s < F.size
    · have r := (r s).1 l
      rw [e] at r
      cases r with
      | typed _ a _ => cases a with | type _ j => exact j.2.1.plain
      | turned _ _ _ f => exact fall f
    · exact h s t (e ▸ ((r s).2 l).symm)
  | clash _ _ a => exact on a
  | settle _ _ _ a => exact on a

end Migrate
