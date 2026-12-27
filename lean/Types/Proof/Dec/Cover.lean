module

public import Types.Dec.Cover
public import Types.Proof.Cover
import all Types.Spec.Cover
import all Types.Dec.Cover

public section

/-! Correctness of the coverage matrix (03 §3.8). -/

namespace Types.Match

variable {T : Type} {split : Split T}

namespace Matrix

variable {t : T} {ts us : List T} {rows : Table} {ps qs vs ws : List Pat}
  {p v w : Pat} {g : Tag} {cs : List (Tag × List T)}

def Aligned (R : T → Pat → Prop) (ts : List T) (ps : List Pat) : Prop :=
  ts.length = ps.length ∧ ∀ x ∈ ts.zip ps, R x.1 x.2

variable {R : T → Pat → Prop}

@[simp] theorem aligned_cons :
    Aligned R (t :: ts) (p :: ps) ↔ R t p ∧ Aligned R ts ps := by
  simp [Aligned, and_left_comm]

theorem aligned_append (l : us.length = ps.length) :
    Aligned R (us ++ ts) (ps ++ vs) ↔ Aligned R us ps ∧ Aligned R ts vs := by
  simp only [Aligned, List.zip_append l, List.forall_mem_append, List.length_append, l,
    Nat.add_left_cancel_iff, true_and, and_left_comm]

theorem aligned_any (h : ∀ t, R t .any) (ts : List T) :
    Aligned R ts (List.replicate ts.length .any) := by
  refine ⟨(List.length_replicate ..).symm, ?_⟩
  rintro ⟨t, p⟩ m
  obtain rfl := (List.mem_replicate.mp (List.of_mem_zip m).2).2
  exact h t

def Typed (split : Split T) (ts : List T) (rows : Table) : Prop :=
  ∀ r ∈ rows, Aligned (Fits split) ts r.2

def Avoid (ps vs : List Pat) : Prop :=
  ∃ x ∈ ps.zip vs, Misses x.1 x.2

@[simp] theorem avoid_cons :
    Avoid (p :: ps) (v :: vs) ↔ Misses p v ∨ Avoid ps vs := by
  simp [Avoid]

theorem avoid_append (l : ps.length = qs.length) :
    Avoid (ps ++ vs) (qs ++ ws) ↔ Avoid ps qs ∨ Avoid vs ws := by
  simp only [Avoid, List.zip_append l, List.mem_append]
  constructor
  · rintro ⟨x, m | m, h⟩
    · exact .inl ⟨x, m, h⟩
    · exact .inr ⟨x, m, h⟩
  · rintro (⟨x, m, h⟩ | ⟨x, m, h⟩)
    · exact ⟨x, .inl m, h⟩
    · exact ⟨x, .inr m, h⟩

@[simp] theorem avoid_any (n : Nat) : ¬ Avoid (List.replicate n .any) vs := by
  rintro ⟨⟨p, v⟩, m, h⟩
  obtain rfl := (List.mem_replicate.mp (List.of_mem_zip m).1).2
  cases h

@[simp] theorem any_misses : ¬ Misses .any v := by intro h; cases h

@[simp] theorem tag_misses_any : ¬ Misses (.tag g ps) .any := by intro h; cases h

@[simp] theorem tag_misses : Misses (.tag g ps) (.tag g vs) ↔ Avoid ps vs := by
  constructor
  · intro h
    cases h with
    | tag ne => exact absurd rfl ne
    | part m h => exact ⟨_, m, h⟩
  · rintro ⟨_, m, h⟩
    exact .part m h

/-- A description missed by all rows whose branch satisfies `use`. -/
def Gap (split : Split T) (ts : List T) (rows : Table) (use : Nat → Prop)
    (vs : List Pat) : Prop :=
  Aligned (Stands split) ts vs ∧ ∀ r ∈ rows, use r.1 → Avoid r.2 vs

/-- Lexicographic extension of equality or `Before` to a row. -/
inductive First (split : Split T) : List T → List Pat → List Pat → Prop where
  | same {ts : List T} {vs : List Pat} : First split ts vs vs
  | head {t : T} {ts : List T} {v w : Pat} {vs ws : List Pat} :
      Before split t v w → First split (t :: ts) (v :: vs) (w :: ws)
  | tail {t : T} {ts : List T} {v : Pat} {vs ws : List Pat} :
      First split ts vs ws → First split (t :: ts) (v :: vs) (v :: ws)

theorem First.cons (h : First split (t :: ts) (v :: vs) (w :: ws)) :
    Before split t v w ∨ v = w ∧ First split ts vs ws := by
  cases h with
  | same => exact .inr ⟨rfl, .same⟩
  | head b => exact .inl b
  | tail e => exact .inr ⟨rfl, e⟩

theorem First.wrap (e : split t = some cs) (l : us.length = ps.length)
    (l' : us.length = qs.length) (h : First split (us ++ ts) (ps ++ vs) (qs ++ ws))
    {as : List T} {rs : List Pat} (m : (g, as ++ us) ∈ cs) (len : as.length = rs.length) :
    First split (t :: ts) (.tag g (rs ++ ps) :: vs) (.tag g (rs ++ qs) :: ws) := by
  induction us generalizing ps qs as rs with
  | nil =>
    have := List.length_eq_zero_iff.mp l.symm
    have := List.length_eq_zero_iff.mp l'.symm
    subst ps qs
    exact .tail h
  | cons u us ih =>
    cases ps with
    | nil => cases l
    | cons p ps =>
      cases qs with
      | nil => cases l'
      | cons q qs =>
        rcases h.cons with b | ⟨rfl, rest⟩
        · exact .head (.part e m len b)
        · have m' : (g, (as ++ [u]) ++ us) ∈ cs := by simpa using m
          have len' : (as ++ [u]).length = (rs ++ [p]).length := by simp [len]
          simpa using ih (Nat.succ.inj l) (Nat.succ.inj l') rest m' len'

/-- A covered result characterizes *every* prefix. A gap is the first among
those that remain even with all the rows. -/
def Correct (split : Split T) (ts : List T) (G : (Nat → Prop) → List Pat → Prop) :
    Result → Prop
  | .covered k => ∀ j, k ≤ j ↔ ¬ ∃ vs, G (· ≤ j) vs
  | .missing build =>
    G (fun _ => True) (build ()) ∧
    ∀ ws, G (fun _ => True) ws → First split ts (build ()) ws

variable {G H : (Nat → Prop) → List Pat → Prop} {r : Result}

/-- Transport a result through a change of columns. To preserve the first gap,
every target gap must have a source gap whose predecessors map before it. -/
theorem Correct.map {f : List Pat → List Pat} (ok : Correct split ts G r)
    (push : ∀ a v, G a v → H a (f v))
    (pull : ∀ a w, H a w → ∃ u, G a u ∧
      ∀ v, G a v → First split ts v u → First split us (f v) w) :
    Correct split us H (r.map f) := by
  cases r with
  | covered k =>
    intro j
    rw [ok j]
    constructor
    · rintro no ⟨w, hw⟩
      obtain ⟨u, hu, _⟩ := pull _ _ hw
      exact no ⟨u, hu⟩
    · rintro no ⟨v, hv⟩
      exact no ⟨_, push _ _ hv⟩
  | missing build =>
    obtain ⟨hv, first⟩ := ok
    refine ⟨push _ _ hv, fun w hw => ?_⟩
    obtain ⟨u, hu, lift⟩ := pull _ _ hw
    exact lift _ hv (first _ hu)

/-! ## Projecting rows -/

variable {use : Nat → Prop} {f : List Pat → Option (List Pat)}

theorem Typed.projected (h : Typed split ts rows)
    (step : ∀ ps qs, Aligned (Fits split) ts ps → f ps = some qs → Aligned (Fits split) us qs) :
    Typed split us (project f rows) := by
  intro r m
  obtain ⟨s, ms, e⟩ := List.mem_filterMap.mp m
  cases eq : f s.2 with
  | none => simp [eq] at e
  | some qs =>
    simp [eq] at e
    subst r
    exact step _ _ (h s ms) eq

theorem gap_project (valid : Aligned (Stands split) us vs ↔ Aligned (Stands split) ts ws)
    (step : ∀ r ∈ rows, (∀ qs, f r.2 = some qs → Avoid qs vs) ↔ Avoid r.2 ws) :
    Gap split us (project f rows) use vs ↔ Gap split ts rows use ws := by
  refine and_congr valid ⟨?_, ?_⟩
  · intro h r m a
    apply (step r m).mp
    intro qs e
    exact h (r.1, qs) (List.mem_filterMap.mpr ⟨r, m, by simp [e]⟩) a
  · intro h r m a
    obtain ⟨s, ms, e⟩ := List.mem_filterMap.mp m
    cases eq : f s.2 with
    | none => simp [eq] at e
    | some qs =>
      simp [eq] at e
      subst r
      exact (step s ms).mpr (h s ms a) qs eq

theorem Typed.drop (h : Typed split (t :: ts) rows) :
    Typed split ts (project dropHead rows) := by
  apply h.projected
  rintro (_ | ⟨_ | ⟨_, _⟩ | _, _⟩) qs a e <;> simp [dropHead] at e <;> subst qs <;>
    exact (aligned_cons.mp a).2

theorem Typed.wild (h : Typed split (t :: ts) rows) :
    Typed split ts (project wild rows) := by
  apply h.projected
  rintro (_ | ⟨_ | ⟨_, _⟩ | _, _⟩) qs a e <;> simp [Matrix.wild] at e <;> subst qs
  exact (aligned_cons.mp a).2

theorem gap_drop (h : Typed split (t :: ts) rows) (sv : Stands split t v)
    (cond : v = .any ∨ ¬ rows.any named) :
    Gap split ts (project dropHead rows) use vs ↔ Gap split (t :: ts) rows use (v :: vs) := by
  apply gap_project (by simp [sv])
  rintro ⟨i, _ | ⟨_ | ⟨a, qs⟩ | _, ps⟩⟩ m
  · cases (h _ m).1
  · simp [dropHead]
  · rcases cond with rfl | hn
    · simp [dropHead]
    · exact absurd (List.any_eq_true.mpr ⟨_, m, rfl⟩) hn
  · simp [dropHead, Misses.other]

theorem Gap.head (h : Gap split (t :: ts) rows use vs) :
    ∃ v ws, vs = v :: ws ∧ Stands split t v := by
  cases vs with
  | nil => cases h.1.1
  | cons v ws => exact ⟨v, ws, rfl, (aligned_cons.mp h.1).1⟩

theorem drop_correct (h : Typed split (t :: ts) rows) (no : ¬ rows.any named)
    (ok : Correct split ts (Gap split ts (project dropHead rows)) r) :
    Correct split (t :: ts) (Gap split (t :: ts) rows) (r.map (.any :: ·)) := by
  apply ok.map
  · exact fun _ _ => (gap_drop h .any (.inl rfl)).mp
  · intro a w hw
    obtain ⟨p, ps, rfl, hp⟩ := hw.head
    refine ⟨ps, (gap_drop h hp (.inr no)).mpr hw, fun _ _ le => ?_⟩
    cases hp with
    | any => exact .tail le
    | tag => exact .head .any

/-! ## Expanding one constructor -/

theorem fit_parts (c : split.Clear) (e : split t = some cs) (m : (g, us) ∈ cs)
    (h : Fits split t (.tag g ps)) : Aligned (Fits split) us ps := by
  cases h with
  | tag e' m' l h =>
    rw [e] at e'
    cases e'
    cases c.one e m m'
    exact ⟨l, h⟩

theorem stands_parts (c : split.Clear) (e : split t = some cs) (m : (g, us) ∈ cs) :
    Stands split t (.tag g ps) ↔ Aligned (Stands split) us ps := by
  constructor
  · intro h
    cases h with
    | tag e' m' l h =>
      rw [e] at e'
      cases e'
      cases c.one e m m'
      exact ⟨l, h⟩
  · exact fun h => .tag e m h.1 h.2

theorem Typed.expand (c : split.Clear) (e : split t = some cs) (m : (g, us) ∈ cs)
    (h : Typed split (t :: ts) rows) :
    Typed split (us ++ ts) (project (expand g us.length) rows) := by
  apply h.projected
  rintro (_ | ⟨_ | ⟨a, ps⟩ | _, rest⟩) qs hq eq <;> simp [Matrix.expand] at eq
  · subst qs
    have rep := aligned_any (R := Fits split) (fun _ => .any) us
    exact (aligned_append rep.1).mpr ⟨rep, (aligned_cons.mp hq).2⟩
  · obtain ⟨rfl, rfl⟩ := eq
    obtain ⟨f, fs⟩ := aligned_cons.mp hq
    have parts := fit_parts c e m f
    exact (aligned_append parts.1).mpr ⟨parts, fs⟩

theorem gap_expand (c : split.Clear) (e : split t = some cs) (m : (g, us) ∈ cs)
    (h : Typed split (t :: ts) rows) (l : us.length = ps.length) :
    Gap split (us ++ ts) (project (expand g us.length) rows) use (ps ++ vs) ↔
    Gap split (t :: ts) rows use (.tag g ps :: vs) := by
  apply gap_project (by rw [aligned_append l, aligned_cons, stands_parts c e m])
  rintro ⟨i, _ | ⟨_ | ⟨a, qs⟩ | _, rest⟩⟩ mr
  · cases (h _ mr).1
  · have len : (List.replicate us.length Pat.any).length = ps.length := by simp [l]
    simp [expand, avoid_append len]
  · by_cases eq : a = g
    · subst a
      have f := (aligned_cons.mp (h _ mr)).1
      have len := (fit_parts c e m f).1.symm.trans l
      simp [expand, avoid_append len]
    · simp [expand, eq, Misses.tag eq]
  · simp [expand, Misses.other]

def CaseGap (split : Split T) (t : T) (ts : List T) (rows : Table) (g : Tag)
    (a : Nat → Prop) (vs : List Pat) : Prop :=
  Gap split (t :: ts) rows a vs ∧ ∃ ps ws, vs = .tag g ps :: ws

theorem pack_append (l : us.length = ps.length) :
    pack g us.length (ps ++ vs) = .tag g ps :: vs := by
  simp only [pack, l, List.take_left, List.drop_left]

theorem Gap.parts (h : Gap split (us ++ ts) rows use vs) :
    ∃ ps ws, vs = ps ++ ws ∧ us.length = ps.length := by
  have l := h.1.1
  rw [List.length_append] at l
  exact ⟨_, _, (List.take_append_drop us.length vs).symm,
    (List.length_take_of_le (by omega)).symm⟩

theorem expand_correct (c : split.Clear) (e : split t = some cs) (m : (g, us) ∈ cs)
    (h : Typed split (t :: ts) rows)
    (ok : Correct split (us ++ ts) (Gap split (us ++ ts) (project (expand g us.length) rows)) r) :
    Correct split (t :: ts) (CaseGap split t ts rows g) (r.map (pack g us.length)) := by
  apply ok.map
  · intro a v hv
    obtain ⟨ps, vs, rfl, l⟩ := hv.parts
    rw [pack_append l]
    exact ⟨(gap_expand c e m h l).mp hv, _, _, rfl⟩
  · rintro a w ⟨hw, qs, ws, rfl⟩
    have l := ((stands_parts c e m).mp (aligned_cons.mp hw.1).1).1
    refine ⟨_, (gap_expand c e m h l).mpr hw, fun v hv le => ?_⟩
    obtain ⟨ps, vs, rfl, len⟩ := hv.parts
    rw [pack_append len]
    exact le.wrap (as := []) (rs := []) e len l m rfl

/-! ## A case that no row names -/

theorem gap_wild (h : Typed split (t :: ts) rows) (no : ¬ rows.any (names g))
    (sv : Stands split t (.tag g ps)) :
    Gap split ts (project wild rows) use vs ↔
    Gap split (t :: ts) rows use (.tag g ps :: vs) := by
  apply gap_project (by simp [sv])
  rintro ⟨i, _ | ⟨_ | ⟨a, qs⟩ | _, rest⟩⟩ mr
  · cases (h _ mr).1
  · simp [wild]
  · have ne : a ≠ g := by
      intro eq
      exact no (List.any_eq_true.mpr ⟨_, mr, by simp [names, eq]⟩)
    simp [wild, Misses.tag ne]
  · simp [wild, Misses.other]

theorem First.any_prefix (h : First split ts vs ws) (sv : Aligned (Stands split) us ps) :
    First split (us ++ ts) (List.replicate us.length .any ++ vs) (ps ++ ws) := by
  induction us generalizing ps with
  | nil =>
    have l := List.length_eq_zero_iff.mp sv.1.symm
    subst ps
    exact h
  | cons u us ih =>
    cases ps with
    | nil => cases sv.1
    | cons p ps =>
      obtain ⟨s, ss⟩ := aligned_cons.mp sv
      rw [List.length_cons, List.replicate_succ, List.cons_append, List.cons_append,
        List.cons_append]
      cases s with
      | any => exact .tail (ih ss)
      | tag => exact .head .any

theorem wild_correct (c : split.Clear) (e : split t = some cs) (m : (g, us) ∈ cs)
    (h : Typed split (t :: ts) rows) (no : ¬ rows.any (names g))
    (ok : Correct split ts (Gap split ts (project wild rows)) r) :
    Correct split (t :: ts) (CaseGap split t ts rows g)
      (r.map (.tag g (List.replicate us.length .any) :: ·)) := by
  have rep := aligned_any (R := Stands split) (fun _ => .any) us
  apply ok.map
  · intro a v hv
    exact ⟨(gap_wild h no ((stands_parts c e m).mpr rep)).mp hv, _, _, rfl⟩
  · rintro a w ⟨hw, qs, ws, rfl⟩
    have s := (aligned_cons.mp hw.1).1
    have parts := (stands_parts c e m).mp s
    refine ⟨_, (gap_wild h no s).mpr hw, fun _ _ le => ?_⟩
    exact (le.any_prefix parts).wrap (as := []) (rs := []) e rep.1 parts.1 m rfl

/-! ## Taking cases in declaration order -/

def CasesGap (split : Split T) (t : T) (ts : List T) (rows : Table)
    (cs : List (Tag × List T)) (a : Nat → Prop) (vs : List Pat) : Prop :=
  ∃ x ∈ cs, CaseGap split t ts rows x.1 a vs

theorem Gap.restrict (h : Gap split ts rows (fun _ => True) vs) :
    Gap split ts rows use vs :=
  ⟨h.1, fun r m _ => h.2 r m trivial⟩

theorem across_correct {pre : List (Tag × List T)} (e : split t = some (pre ++ cs))
    {check : Tag × List T → Result}
    (ok : ∀ x ∈ cs, Correct split (t :: ts) (CaseGap split t ts rows x.1) (check x)) :
    Correct split (t :: ts) (CasesGap split t ts rows cs) (across check cs) := by
  induction cs generalizing pre with
  | nil => simp [across, Correct, CasesGap]
  | cons x xs ih =>
    have hx := ok x (.head _)
    have ht := ih (pre := pre ++ [x]) (by simpa using e) (fun y m => ok y (.tail _ m))
    rw [across]
    cases ex : check x with
    | missing build =>
      rw [ex] at hx
      obtain ⟨h, first⟩ := hx
      refine ⟨⟨x, .head _, h⟩, ?_⟩
      rintro ws ⟨y, m, hy⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact first _ hy
      · obtain ⟨as, bs, rfl⟩ := List.append_of_mem m
        obtain ⟨ps, vs, v⟩ := h.2
        obtain ⟨qs, ws, w⟩ := hy.2
        rw [v, w]
        exact .head (.case (as := pre) (g := x) (bs := as) (h := y) (cs := bs) (by simpa using e))
    | covered k =>
      rw [ex] at hx
      cases et : across check xs with
      | missing build =>
        rw [et] at ht
        obtain ⟨⟨y, m, h⟩, first⟩ := ht
        refine ⟨⟨y, .tail _ m, h⟩, ?_⟩
        rintro ws ⟨z, mz, hz⟩
        rcases List.mem_cons.mp mz with rfl | mz
        · exact absurd ⟨ws, hz.1.restrict, hz.2⟩ ((hx k).mp (Nat.le_refl _))
        · exact first _ ⟨z, mz, hz⟩
      | covered j =>
        rw [et] at ht
        intro i
        rw [Nat.max_le, hx i, ht i]
        constructor
        · rintro ⟨no, rest⟩ ⟨ws, y, m, hy⟩
          rcases List.mem_cons.mp m with rfl | m
          · exact no ⟨ws, hy⟩
          · exact rest ⟨ws, y, m, hy⟩
        · intro no
          constructor
          · rintro ⟨ws, h⟩
            exact no ⟨ws, x, .head _, h⟩
          · rintro ⟨ws, y, m, hy⟩
            exact no ⟨ws, y, .tail _ m, hy⟩

/-- A gap headed by `_` remains a gap for any more specific head. -/
theorem Gap.refine (h : Gap split (t :: ts) rows use (.any :: vs)) (sv : Stands split t v) :
    Gap split (t :: ts) rows use (v :: vs) := by
  refine ⟨aligned_cons.mpr ⟨sv, (aligned_cons.mp h.1).2⟩, ?_⟩
  rintro ⟨i, _ | ⟨p, ps⟩⟩ m a
  · have := h.2 _ m a
    simp [Avoid] at this
  · rcases avoid_cons.mp (h.2 _ m a) with d | d
    · cases d
      exact avoid_cons.mpr (.inl .other)
    · exact avoid_cons.mpr (.inr d)

theorem cases_gap_iff (e : split t = some cs) (ne : cs ≠ []) :
    (∃ vs, CasesGap split t ts rows cs use vs) ↔ ∃ vs, Gap split (t :: ts) rows use vs := by
  constructor
  · rintro ⟨vs, _, _, h, _⟩
    exact ⟨vs, h⟩
  · rintro ⟨vs, h⟩
    obtain ⟨v, ws, rfl, sv⟩ := h.head
    cases sv with
    | any =>
      obtain ⟨⟨g, us⟩, m⟩ := List.exists_mem_of_ne_nil cs ne
      have rep := aligned_any (R := Stands split) (fun _ => .any) us
      exact ⟨_, _, m, h.refine (.tag e m rep.1 rep.2), _, _, rfl⟩
    | tag e' m _ _ =>
      rw [e] at e'
      cases e'
      exact ⟨_, _, m, h, _, _, rfl⟩

theorem prefer_correct (e : split t = some cs) (ne : cs ≠ [])
    (h : Typed split (t :: ts) rows) {s : Result}
    (skip : Correct split ts (Gap split ts (project dropHead rows)) s)
    (ok : Correct split (t :: ts) (CasesGap split t ts rows cs) r) :
    Correct split (t :: ts) (Gap split (t :: ts) rows)
      (preferAny (fun _ => s.map (.any :: ·)) r) := by
  cases r with
  | covered k =>
    intro j
    rw [ok j, cases_gap_iff e ne]
  | missing build =>
    obtain ⟨⟨_, _, hv, _⟩, first⟩ := ok
    cases s with
    | covered k =>
      refine ⟨hv, fun ws hw => ?_⟩
      obtain ⟨v, vs, rfl, sv⟩ := hw.head
      cases sv with
      | any =>
        have gap := (gap_drop h .any (.inl rfl)).mpr hw
        exact absurd ⟨vs, gap.restrict⟩ ((skip k).mp (Nat.le_refl _))
      | tag e' m _ _ =>
        rw [e] at e'
        cases e'
        exact first _ ⟨_, m, hw, _, _, rfl⟩
    | missing earlier =>
      obtain ⟨hu, least⟩ := skip
      refine ⟨(gap_drop h .any (.inl rfl)).mp hu, fun ws hw => ?_⟩
      obtain ⟨v, vs, rfl, sv⟩ := hw.head
      cases sv with
      | any => exact .tail (least _ ((gap_drop h .any (.inl rfl)).mpr hw))
      | tag => exact .head .any

/-! ## Solving the matrix -/

theorem nil_correct (rows : Table) :
    Correct split [] (Gap split [] rows) (solve split [] rows) := by
  rw [solve.eq_def]
  cases e : (rows.map Prod.fst).min? with
  | none =>
    have empty := List.map_eq_nil_iff.mp (List.min?_eq_none_iff.mp e)
    subst rows
    refine ⟨by simp [Gap, Aligned], fun ws hw => ?_⟩
    have len := List.length_eq_zero_iff.mp hw.1.1.symm
    subst ws
    exact .same
  | some k =>
    obtain ⟨m, least⟩ := List.min?_eq_some_iff.mp e
    obtain ⟨r, mr, rfl⟩ := List.mem_map.mp m
    intro j
    constructor
    · rintro bound ⟨vs, h⟩
      have no := h.2 r mr bound
      have len := List.length_eq_zero_iff.mp h.1.1.symm
      simp [Avoid, len] at no
    · intro no
      apply Classical.byContradiction
      intro lt
      refine no ⟨[], by simp [Aligned], fun s ms le => ?_⟩
      exact absurd (Nat.le_trans (least _ (List.mem_map.mpr ⟨s, ms, rfl⟩)) le) lt

theorem Typed.cases (h : Typed split (t :: ts) rows) (yes : rows.any named) :
    ∃ cs, split t = some cs ∧ cs ≠ [] := by
  obtain ⟨⟨i, ps⟩, m, a⟩ := List.any_eq_true.mp yes
  rcases ps with _ | ⟨_ | ⟨g, qs⟩ | _, rest⟩ <;> try cases a
  have fit := (aligned_cons.mp (h _ m)).1
  cases fit with
  | tag e mem _ _ => exact ⟨_, e, List.ne_nil_of_mem mem⟩

theorem solve_correct (c : split.Clear) (h : Typed split ts rows) :
    Correct split ts (Gap split ts rows) (solve split ts rows) := by
  induction ts, rows using solve.induct split with
  | case1 | case2 => exact nil_correct _
  | case3 rows t ts yes drop wild parts =>
    obtain ⟨cs, e, ne⟩ := h.cases yes
    rw [solve.eq_def]
    simp only [yes, ↓reduceDIte, e, Option.getD_some]
    apply prefer_correct e ne h (drop h.drop)
    apply across_correct (pre := []) e
    rintro ⟨g, us⟩ m
    split
    · exact expand_correct c e m h (parts _ (h.expand c e m))
    · rename_i no
      exact wild_correct c e m h no (wild h.wild)
  | case4 rows t ts no drop =>
    rw [solve.eq_def]
    simp only [no]
    exact drop_correct h no (drop h.drop)

/-! ## The initial column -/

variable {rs : List Row} {k : Nat}

def initial (rs : List Row) : Table := rs.map fun r => (r.1, [r.2])

theorem initial_typed (h : ∀ r ∈ rs, Fits split t r.2) : Typed split [t] (initial rs) := by
  intro r m
  obtain ⟨s, ms, rfl⟩ := List.mem_map.mp m
  exact aligned_cons.mpr ⟨h s ms, by simp [Aligned]⟩

theorem Gap.single (h : Gap split [t] (initial rs) use vs) : ∃ v, vs = [v] := by
  obtain ⟨p, ps, rfl, _⟩ := h.head
  have eq := List.length_eq_zero_iff.mp (aligned_cons.mp h.1).2.1.symm
  subst ps
  exact ⟨p, rfl⟩

theorem single_gap :
    Gap split [t] (initial rs) use [v] ↔
    Stands split t v ∧ ∀ r ∈ rs, use r.1 → Misses r.2 v := by
  simp only [Gap, initial, List.forall_mem_map]
  simp [Aligned, Avoid]

theorem small_iff (small : ¬ Large split t rs) :
    CoveredBy split t rs k ↔ ¬ ∃ vs, Gap split [t] (initial rs) (· ≤ k) vs := by
  constructor
  · rintro covered ⟨vs, gap⟩
    obtain ⟨v, rfl⟩ := gap.single
    obtain ⟨sv, miss⟩ := single_gap.mp gap
    rcases covered with ⟨r, m, bound, eq⟩ | ⟨_, no⟩
    · have := miss r m bound
      rw [eq] at this
      cases this
    · refine no v ⟨sv, fun r m => ?_⟩
      obtain ⟨m, a⟩ := List.mem_filter.mp m
      exact miss r m (of_decide_eq_true a)
  · intro no
    refine .inr ⟨small, fun v hv => ?_⟩
    exact no ⟨[v], single_gap.mpr ⟨hv.1, fun r m a =>
      hv.2 r (List.mem_filter.mpr ⟨m, decide_eq_true a⟩)⟩⟩

theorem small_correct (small : ¬ Large split t rs)
    (ok : Correct split [t] (Gap split [t] (initial rs)) r) :
    Covers split t rs (match (generalizing := false) r with
      | .covered k => .covered k
      | .missing build => .missing ((build ()).headD .any)) := by
  cases r with
  | covered k =>
    refine .covered ((small_iff small).mpr ((ok k).mp (Nat.le_refl _))) ?_
    intro j lt cov
    exact Nat.not_le_of_gt lt ((ok j).mpr ((small_iff small).mp cov))
  | missing build =>
    obtain ⟨gap, first⟩ := ok
    obtain ⟨v, eq⟩ := gap.single
    rw [eq] at gap first
    simp only [eq, List.headD_cons]
    obtain ⟨sv, miss⟩ := single_gap.mp gap
    refine .missing small ⟨sv, fun r m => miss r m trivial⟩ ?_
    intro w hw
    have h := first [w] (single_gap.mpr ⟨hw.1, fun r m _ => hw.2 r m⟩)
    exact h.cons.elim Or.inr (fun e => .inl e.1)

theorem any_mem :
    k ∈ (rs.filterMap fun r => match r.2 with
      | .any => some r.1
      | _ => none) ↔ ∃ r ∈ rs, r.1 = k ∧ r.2 = .any := by
  rw [List.mem_filterMap]
  apply exists_congr
  rintro ⟨i, p⟩
  cases p <;> simp

theorem large_correct (big : Large split t rs) : Covers split t rs (cover split t rs) := by
  rw [cover, ite_eq_left big]
  split
  next k e =>
    obtain ⟨m, least⟩ := List.min?_eq_some_iff.mp e
    obtain ⟨r, mr, rfl, eq⟩ := any_mem.mp m
    refine .covered (.inl ⟨r, mr, Nat.le_refl _, eq⟩) ?_
    rintro j lt (⟨s, ms, le, es⟩ | ⟨small, _⟩)
    · exact Nat.not_le_of_gt lt (Nat.le_trans (least _ (any_mem.mpr ⟨s, ms, rfl, es⟩)) le)
    · exact small big
  next e =>
    have empty := List.min?_eq_none_iff.mp e
    refine .large big ?_
    intro r m eq
    have none := List.filterMap_eq_nil_iff.mp empty r m
    rw [eq] at none
    cases none

end Matrix

/-- On typed rows the decision is exactly the answer specified by `Covers`. -/
theorem cover_iff (c : split.Clear) {t : T} {rows : List Row}
    (h : ∀ r ∈ rows, Fits split t r.2) {a : Answer} :
    cover split t rows = a ↔ Covers split t rows a := by
  suffices ok : Covers split t rows (cover split t rows) from
    ⟨fun eq => eq ▸ ok, fun ha => ok.unique c ha⟩
  by_cases big : Large split t rows
  · exact Matrix.large_correct big
  · rw [cover, ite_eq_right big]
    exact Matrix.small_correct big (Matrix.solve_correct c (Matrix.initial_typed h))

end Types.Match
