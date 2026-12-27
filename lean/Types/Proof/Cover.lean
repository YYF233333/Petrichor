module

public import Types.Spec.Cover
import all Types.Spec.Cover

public section

/-
What the answer to "does this `match` cover everything" says about the values
of a running program.
-/

namespace Types.Match

variable {T : Type} {split : Split T}

/-- `p` takes the value `v`. -/
inductive Takes : Pat → Pat → Prop where
  | any {v : Pat} : Takes .any v
  | tag {g : Tag} {ps vs : List Pat} : ps.length = vs.length →
      (∀ x ∈ ps.zip vs, Takes x.1 x.2) → Takes (.tag g ps) (.tag g vs)

/-- `v` is a whole value of type `t`: it says `_` only for what no pattern can
tell apart. -/
inductive Whole (split : Split T) : T → Pat → Prop where
  | any {t : T} : split t = none → Whole split t .any
  | tag {t : T} {cs : List (Tag × List T)} {g : Tag} {ts : List T} {vs : List Pat} :
      split t = some cs → (g, ts) ∈ cs → ts.length = vs.length →
      (∀ x ∈ ts.zip vs, Whole split x.1 x.2) → Whole split t (.tag g vs)

theorem Whole.stands {t : T} {v : Pat} (h : Whole split t v) : Stands split t v := by
  induction h with
  | any => exact .any
  | tag e m l _ ih => exact .tag e m l ih

theorem Split.Clear.one (c : split.Clear) {t : T} {cs : List (Tag × List T)} (e : split t = some cs)
    {g : Tag} {ts us : List T} (m : (g, ts) ∈ cs) (m' : (g, us) ∈ cs) : ts = us := by
  have n := c t cs e
  clear e
  induction cs with
  | nil => cases m
  | cons a cs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at n
    rcases List.mem_cons.mp m with e | h <;> rcases List.mem_cons.mp m' with e' | h'
    · cases e.trans e'.symm; rfl
    · subst e; exact absurd rfl (n.1 (g, us) h')
    · subst e'; exact absurd rfl (n.1 (g, ts) h)
    · exact ih h h' n.2

/-- Three lists side by side. -/
theorem zip_mid {A B C : Type} {as : List A} {bs : List B} {cs : List C} (l : as.length = bs.length)
    {x : B × C} (m : x ∈ bs.zip cs) : ∃ a, (a, x.1) ∈ as.zip bs ∧ (a, x.2) ∈ as.zip cs := by
  induction as generalizing bs cs with
  | nil => cases bs with | nil => cases m | cons => cases l
  | cons a as ih =>
    cases bs with
    | nil => cases l
    | cons b bs =>
      cases cs with
      | nil => cases m
      | cons c cs =>
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨a, .head _, .head _⟩
        · obtain ⟨a, h, h'⟩ := ih (Nat.succ.inj l) m
          exact ⟨a, .tail _ h, .tail _ h'⟩

/-- A pattern takes a whole value, or is not known to. -/
theorem Fits.takes_or (c : split.Clear) {t : T} {p v : Pat} (f : Fits split t p)
    (w : Whole split t v) : Takes p v ∨ Misses p v := by
  induction f generalizing v with
  | any => exact .inl .any
  | other => exact .inr .other
  | @tag t cs g ts ps e m l _ ih =>
    cases w with
    | any n => rw [e] at n; cases n
    | @tag _ cs' h us vs e' m' l' w =>
      rw [e] at e'; cases e'
      by_cases gh : g = h
      · subst gh
        cases c.one e m m'
        by_cases none : ∃ x ∈ ps.zip vs, Misses x.1 x.2
        · obtain ⟨x, m, h⟩ := none; exact .inr (.part m h)
        · refine .inl (.tag (l.symm.trans l') fun x mx => ?_)
          obtain ⟨a, h, h'⟩ := zip_mid l mx
          exact (ih (a, x.1) h (w (a, x.2) h')).resolve_right fun n => none ⟨x, mx, n⟩
      · exact .inr (.tag gh)

/-- **What `covered` promises**: every value of the type goes into a branch up to
that one, so that the branches after it are never reached. -/
theorem CoveredBy.takes (c : split.Clear) {t : T} {rows : List Row} {k : Nat}
    (f : ∀ r ∈ rows, Fits split t r.2) (h : CoveredBy split t rows k) {v : Pat}
    (w : Whole split t v) : ∃ r ∈ rows, r.1 ≤ k ∧ Takes r.2 v := by
  rcases h with ⟨r, m, l, e⟩ | ⟨_, h⟩
  · exact ⟨r, m, l, e ▸ .any⟩
  · refine Classical.byContradiction fun n => h v ⟨w.stands, fun r m => ?_⟩
    obtain ⟨m, l⟩ := List.mem_filter.mp m
    exact ((f r m).takes_or c w).resolve_left fun x => n ⟨r, m, of_decide_eq_true l, x⟩

theorem Misses.not_takes {p v w : Pat} (h : Misses p v) (d : Takes v w) : ¬ Takes p w := by
  induction h generalizing w with
  | other => intro x; cases x
  | tag n => cases d; intro x; cases x; exact n rfl
  | @part g ps vs x m _ ih =>
    cases d with
    | @tag _ _ ws l d =>
      intro t
      cases t with
      | tag l' t =>
        obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp m
        simp only [List.length_zip] at hi
        rw [List.getElem_zip] at e
        subst e
        have at_ {as : List Pat} (h : i < as.length) (h' : i < ws.length) :
            (as[i], ws[i]) ∈ as.zip ws :=
          List.mem_iff_getElem.mpr ⟨i, by simp only [List.length_zip]; omega, by simp⟩
        exact ih (d _ (at_ (by omega) (by omega))) (t _ (at_ (by omega) (by omega)))

/-- **What `missing` promises**: no branch takes any value of that description. -/
theorem Missing.takes {t : T} {rows : List Row} {v w : Pat} (h : Missing split t rows v)
    (d : Takes v w) : ∀ r ∈ rows, ¬ Takes r.2 w := fun r m => (h.2 r m).not_takes d

/-! ## One answer -/

theorem split_one {A : Type} {xs ys zs ws : List A} {a : A} (n : (xs ++ a :: ys).Nodup)
    (e : xs ++ a :: ys = zs ++ a :: ws) : xs = zs ∧ ys = ws := by
  induction xs generalizing zs with
  | nil =>
    cases zs with
    | nil => cases e; exact ⟨rfl, rfl⟩
    | cons z zs => injection e with h h'; subst h h'; simp at n
  | cons x xs ih =>
    cases zs with
    | nil => injection e with h h'; subst h; simp at n
    | cons z zs =>
      injection e with h h'
      subst h
      obtain ⟨rfl, rfl⟩ := ih (List.nodup_cons.mp n).2 h'
      exact ⟨rfl, rfl⟩

theorem Before.irrefl (c : split.Clear) {t : T} {v w : Pat} (h : Before split t v w) : v ≠ w := by
  induction h with
  | any => simp
  | @case t as bs cs g h vs ws e =>
    have n := c _ _ e
    intro x; injection x with x
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append] at n
    have := (List.nodup_append.mp n).2.1
    exact (List.nodup_cons.mp this).1 (by simp [x])
  | part _ _ _ _ ih =>
    intro x; injection x with _ x
    injection List.append_cancel_left x with x
    exact ih x

theorem Before.asymm (c : split.Clear) {t : T} {v w : Pat} (h : Before split t v w) :
    ¬ Before split t w v := by
  induction h with
  | any => intro x; cases x
  | @case t as bs cs g h vs ws e =>
    have n := c _ _ e
    intro x
    generalize ew : Pat.tag h.1 ws = w' at x
    generalize ev : Pat.tag g.1 vs = v' at x
    cases x with
    | any => cases ew
    | @case _ as' bs' cs' h' g' _ _ e' =>
      injection ew with ew; injection ev with ev
      rw [e] at e'
      injection e' with e'
      have e' := congrArg (List.map (·.1)) e'
      simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, ← ew, ← ev]
        at n e'
      -- The first list has `g` before `h`, the second `h` before `g`.
      obtain ⟨r, r'⟩ := split_one (zs := as'.map (·.1) ++ h.1 :: bs'.map (·.1)) n (by simpa using e')
      rw [r] at n
      have := (List.nodup_append.mp n).2.2 h.1 (by simp) h.1 (by simp)
      exact this rfl
    | part _ _ _ _ =>
      injection ew with ew; injection ev with ev
      simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append] at n
      have := (List.nodup_append.mp n).2.1
      exact (List.nodup_cons.mp this).1 (by simp [ev.trans ew.symm])
  | @part t cs g as bs u us vs ws v w e m l b ih =>
    intro x
    generalize ew : Pat.tag g (us ++ w :: ws) = w' at x
    generalize ev : Pat.tag g (us ++ v :: vs) = v' at x
    cases x with
    | any => cases ew
    | @case _ as' bs' cs' h' g' _ _ e' =>
      have n := c _ _ e'
      injection ew with ew; injection ev with ev
      simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append] at n
      have := (List.nodup_append.mp n).2.1
      exact (List.nodup_cons.mp this).1 (by simp [ew.symm.trans ev])
    | @part _ cs' g' as' bs' u' us' vs' ws' v' w' e' m' l' b' =>
      injection ew with ew ew'; injection ev with ev ev'
      subst ew
      rw [e] at e'; cases e'
      have ea := c.one e m m'
      -- Both differ first at the same part.
      have key : us = us' := by
        have ne := b.irrefl c
        have ne' := b'.irrefl c
        clear ih b b' m m' l l' ea
        induction us generalizing us' with
        | nil =>
          cases us' with
          | nil => rfl
          | cons a us' =>
            injection ew' with x; injection ev' with y
            exact absurd (y.trans x.symm) ne
        | cons a us ih =>
          cases us' with
          | nil =>
            injection ew' with x; injection ev' with y
            exact absurd (x.symm.trans y) ne'
          | cons a' us' =>
            injection ew' with x ew'; injection ev' with y ev'
            subst x
            exact congrArg _ (ih ew' ev')
      subst key
      obtain ⟨_, ea⟩ := List.append_inj ea (l.trans l'.symm)
      injection ea with ea
      subst ea
      injection List.append_cancel_left ew' with x
      injection List.append_cancel_left ev' with y
      subst x y
      exact ih b'

/-- The rows have one answer. -/
theorem Covers.unique (c : split.Clear) {t : T} {rows : List Row} {a b : Answer}
    (h : Covers split t rows a) (h' : Covers split t rows b) : a = b := by
  have no {k : Nat} {v : Pat} (x : CoveredBy split t rows k) (m : Missing split t rows v) : False := by
    rcases x with ⟨r, mr, _, e⟩ | ⟨_, x⟩
    · have := m.2 r mr; rw [e] at this; cases this
    · exact x v ⟨m.1, fun r mr => m.2 r (List.mem_filter.mp mr).1⟩
  have big {k : Nat} (l : Large split t rows) (n : ∀ r ∈ rows, r.2 ≠ .any)
      (x : CoveredBy split t rows k) : False := by
    rcases x with ⟨r, m, _, e⟩ | ⟨s, _⟩
    · exact n r m e
    · exact s l
  cases h with
  | @covered k x n =>
    cases h' with
    | @covered j y n' =>
      rcases Nat.lt_trichotomy k j with l | rfl | l
      · exact absurd x (n' _ l)
      · rfl
      · exact absurd y (n _ l)
    | missing _ m => exact (no x m).elim
    | large l y => exact (big l y x).elim
  | missing s m f =>
    cases h' with
    | covered x => exact (no x m).elim
    | missing _ m' f' =>
      rcases f _ m' with rfl | b
      · rfl
      · rcases f' _ m with rfl | b'
        · rfl
        · exact absurd b' (b.asymm c)
    | large l => exact absurd l s
  | large l x =>
    cases h' with
    | covered y => exact (big l x y).elim
    | missing s => exact absurd l s
    | large => rfl

end Types.Match
