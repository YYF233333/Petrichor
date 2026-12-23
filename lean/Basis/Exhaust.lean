import Types.Proof.Dec.Cover
import SpecAudit.Cover
import Basis.Form

/- That a `match` covers every value is what its rule finds (03 §3.8 items 2 and 3). The rule speaks of patterns alone. Here a value is a tree of
cases, and a pattern takes it or does not. -/

namespace Basis.Match
open Types Types.Match Types.Match.Matrix

variable {T : Type} {split : Split T}

/-- A value, as far as a pattern can look into it: its case with a value for each part. Of a type without cases, such as `int`, nothing is seen. -/
inductive Val where
  | case (g : Tag) (parts : List Val)
  | plain

mutual
/-- `v` is a value of type `t`. -/
def Is (split : Split T) : T → Val → Prop
  | t, .case g vs => ∃ cs ts, split t = some cs ∧ (g, ts) ∈ cs ∧ Are split ts vs
  | t, .plain => split t = none
def Are (split : Split T) : List T → List Val → Prop
  | [], [] => True
  | t :: ts, v :: vs => Is split t v ∧ Are split ts vs
  | _, _ => False
end

mutual
/-- The pattern is known to take the value. `other`, such as a number that is read when the program runs, is not known to take any. -/
def Takes : Pat → Val → Prop
  | .any, _ => True
  | .tag g ps, .case h vs => g = h ∧ TakeAll ps vs
  | _, _ => False
def TakeAll : List Pat → List Val → Prop
  | [], [] => True
  | p :: ps, v :: vs => Takes p v ∧ TakeAll ps vs
  | _, _ => False
end

mutual
/-- The value as a pattern that looks as deep as there is something to see. -/
def seen : Val → Pat
  | .case g vs => .tag g (seens vs)
  | .plain => .any
def seens : List Val → List Pat
  | [] => []
  | v :: vs => seen v :: seens vs
end

/-! ## No value escapes -/

mutual
theorem seen_stands (c : split.Clear) : ∀ (v : Val) (t : T), Is split t v → Stands split t (seen v)
  | .case g vs, t, h => by
    obtain ⟨cs, ts, e, m, a⟩ := h
    exact (stands_parts c e m).mpr (seens_stand c vs ts a)
  | .plain, _, _ => .any
theorem seens_stand (c : split.Clear) : ∀ (vs : List Val) (ts : List T), Are split ts vs → Aligned (Stands split) ts (seens vs)
  | [], [], _ => by simp [seens, Aligned]
  | v :: vs, t :: ts, h => aligned_cons.mpr ⟨seen_stands c v t h.1, seens_stand c vs ts h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

mutual
/-- A pattern that does not take a value is found to miss it. -/
theorem seen_missed (c : split.Clear) : ∀ (v : Val) (t : T) (p : Pat), Is split t v → Fits split t p → ¬ Takes p v → Misses p (seen v)
  | .case g vs, t, .tag h ps, a, f, n => by
    obtain ⟨cs, ts, e, m, a⟩ := a
    by_cases s : h = g
    · subst s
      obtain ⟨x, mx, y⟩ := seens_missed c vs ts ps a (fit_parts c e m f) fun k => n ⟨rfl, k⟩
      exact .part mx y
    · exact .tag s
  | .plain, t, .tag h ps, a, f, _ => by cases f with | tag e => rw [show split t = none from a] at e; cases e
  | .case _ _, _, .any, _, _, n => (n trivial).elim
  | .plain, _, .any, _, _, n => (n trivial).elim
  | .case _ _, _, .other, _, _, _ => .other
  | .plain, _, .other, _, _, _ => .other
theorem seens_missed (c : split.Clear) : ∀ (vs : List Val) (ts : List T) (ps : List Pat), Are split ts vs → Aligned (Fits split) ts ps → ¬ TakeAll ps vs →
    ∃ x ∈ ps.zip (seens vs), Misses x.1 x.2
  | [], [], [], _, _, n => (n trivial).elim
  | v :: vs, t :: ts, p :: ps, a, f, n => by
    obtain ⟨f, fs⟩ := aligned_cons.mp f
    by_cases k : Takes p v
    · obtain ⟨x, m, y⟩ := seens_missed c vs ts ps a.2 fs fun ks => n ⟨k, ks⟩
      exact ⟨x, .tail _ m, y⟩
    · exact ⟨(p, seen v), .head _, seen_missed c v t p a.1 f k⟩
  | [], _ :: _, _, a, _, _ => a.elim
  | _ :: _, [], _, a, _, _ => a.elim
  | [], [], _ :: _, _, f, _ => by simp [Aligned] at f
  | _ :: _, _ :: _, [], _, f, _ => by simp [Aligned] at f
end

/-! ## What is missing is a value -/

mutual
/-- Behind a description of what is missing there is a value that no such pattern takes, if every type has one. -/
theorem filled (c : split.Clear) (some_ : ∀ t, ∃ v, Is split t v) : ∀ (d : Pat) (t : T), Stands split t d → ∃ v, Is split t v ∧ ∀ p, Misses p d → ¬ Takes p v
  | .any, t, _ => by
    obtain ⟨v, h⟩ := some_ t
    exact ⟨v, h, fun p m => by cases m with | other => cases v <;> exact id⟩
  | .tag g ds, t, h => by
    cases h with
    | tag e m l a =>
      obtain ⟨vs, k, no⟩ := fills c some_ ds _ ⟨l, a⟩
      refine ⟨.case g vs, ⟨_, _, e, m, k⟩, fun p mi => ?_⟩
      cases mi with
      | other => exact id
      | tag n => exact fun h => n h.1
      | part mx y => exact fun h => no _ ⟨_, mx, y⟩ h.2
  | .other, _, h => by cases h
theorem fills (c : split.Clear) (some_ : ∀ t, ∃ v, Is split t v) : ∀ (ds : List Pat) (ts : List T), Aligned (Stands split) ts ds →
    ∃ vs, Are split ts vs ∧ ∀ ps, (∃ x ∈ ps.zip ds, Misses x.1 x.2) → ¬ TakeAll ps vs
  | [], [], _ => ⟨[], trivial, fun ps ⟨x, m, _⟩ => by simp at m⟩
  | d :: ds, t :: ts, h => by
    obtain ⟨h, hs⟩ := aligned_cons.mp h
    obtain ⟨v, i, n⟩ := filled c some_ d t h
    obtain ⟨vs, is_, ns⟩ := fills c some_ ds ts hs
    refine ⟨v :: vs, ⟨i, is_⟩, fun ps ⟨x, m, y⟩ => ?_⟩
    cases ps with
    | nil => exact id
    | cons p ps =>
      rcases List.mem_cons.mp m with rfl | m
      · exact fun k => n p y k.1
      · exact fun k => ns ps ⟨x, m, y⟩ k.2
  | [], _ :: _, h => by simp [Aligned] at h
  | _ :: _, [], h => by simp [Aligned] at h
end

/-- **A `match` covers a type just where each of its values is taken by a branch without a guard** (03 §3.8 items 2 and 3), as far as the limit on
their number goes. The patterns are those of the branches up to `k`. -/
theorem covered_derived (c : split.Clear) (some_ : ∀ t, ∃ v, Is split t v) {t : T} {rows : List Row} (fits : ∀ r ∈ rows, Fits split t r.2) (small : ¬ Large split t rows) (k : Nat) :
    CoveredBy split t rows k ↔ ∀ v, Is split t v → ∃ r ∈ rows, r.1 ≤ k ∧ Takes r.2 v := by
  constructor
  · rintro (⟨r, m, l, e⟩ | ⟨_, no⟩) v h
    · exact ⟨r, m, l, by rw [e]; cases v <;> trivial⟩
    · refine Classical.byContradiction fun n => no (seen v) ⟨seen_stands c v t h, fun r m => ?_⟩
      obtain ⟨m, l⟩ := List.mem_filter.mp m
      exact seen_missed c v t r.2 h (fits r m) fun k' => n ⟨r, m, by simpa using l, k'⟩
  · refine fun all => .inr ⟨small, fun d miss => ?_⟩
    obtain ⟨v, h, no⟩ := filled c some_ d t miss.1
    obtain ⟨r, m, l, k'⟩ := all v h
    exact no r.2 (miss.2 r (List.mem_filter.mpr ⟨m, by simpa using l⟩)) k'

/-- Also beyond the limit, and for a type without values, nothing that is called covered has a value left. -/
theorem covered_sound (c : split.Clear) {t : T} {rows : List Row} (fits : ∀ r ∈ rows, Fits split t r.2) {k : Nat} (h : CoveredBy split t rows k)
    {v : Val} (i : Is split t v) : ∃ r ∈ rows, r.1 ≤ k ∧ Takes r.2 v := by
  rcases h with ⟨r, m, l, e⟩ | ⟨_, no⟩
  · exact ⟨r, m, l, by rw [e]; cases v <;> trivial⟩
  · refine Classical.byContradiction fun n => no (seen v) ⟨seen_stands c v t i, fun r m => ?_⟩
    obtain ⟨m, l⟩ := List.mem_filter.mp m
    exact seen_missed c v t r.2 i (fits r m) fun k' => n ⟨r, m, by simpa using l, k'⟩

/-! ## Examples -/

open SpecAudit.Cover

/-- `bool`, `int`, a struct with two truth values and a `Chain`: each has a value. -/
def someSplit : Split Bool
  | true => some [(.bool true, []), (.bool false, [])]
  | false => none

theorem someClear : someSplit.Clear := by intro t cs e; cases t <;> cases e; decide
theorem someHas : ∀ t, ∃ v, Is someSplit t v
  | true => ⟨.case (.bool true) [], _, [], rfl, .head _, trivial⟩
  | false => ⟨.plain, rfl⟩

def both : List Row := [(0, yes), (1, no)]
theorem bothFit : ∀ r ∈ both, Fits someSplit true r.2 := by
  intro r m
  simp only [both, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact .tag rfl (.head _) rfl (by simp)
  · exact .tag rfl (.tail _ (.head _)) rfl (by simp)

theorem both_cover : CoveredBy someSplit true both 1 := (covered_derived someClear someHas bothFit (by decide +kernel) 1).mpr fun v h => by
  cases v with
  | plain => cases h
  | case g vs =>
    obtain ⟨cs, ts, e, m, a⟩ := h
    cases e
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases vs <;> first | exact a.elim | skip
    · exact ⟨_, .head _, by decide, rfl, trivial⟩
    · exact ⟨_, .tail _ (.head _), by decide, rfl, trivial⟩
met covered_derived by both_cover

theorem both_sound : ∃ r ∈ both, r.1 ≤ 1 ∧ Takes r.2 (.case (.bool true) []) := covered_sound someClear bothFit both_cover ⟨_, [], rfl, .head _, trivial⟩
met covered_sound by both_sound

/-- The rule is a function, so the search has an end. -/
theorem decided (c : split.Clear) {t : T} {rows : List Row} (h : ∀ r ∈ rows, Fits split t r.2) {a : Match.Answer} : cover split t rows = a ↔ Covers split t rows a :=
  cover_iff c h

theorem both_decided : cover someSplit true both = .large ↔ Covers someSplit true both .large := decided someClear bothFit
met decided by both_decided

/-- `S(a = true, b = true)` and `S(a = false, b = false)` leave out a value with `true` and `false` (03 §3.8 item 3). -/
theorem crossed : ∃ v, Is cases_ .pair v ∧ ∀ p ∈ [Pat.tag .fields [yes, yes], .tag .fields [no, no]], ¬ Takes p v := by
  refine ⟨.case .fields [.case (.bool true) [], .case (.bool false) []], ⟨_, _, rfl, .head _, ⟨_, _, rfl, .head _, trivial⟩, ⟨_, _, rfl, .tail _ (.head _), trivial⟩, trivial⟩, ?_⟩
  simp [Takes, TakeAll]

/-- `Chain.End` and `Chain.Link(tail = _)` take each value of a `Chain`, however long it is. -/
theorem chain {v : Val} (h : Is cases_ .chain v) : ∃ p ∈ [Pat.tag end_ [], .tag link [.any]], Takes p v := by
  cases v with
  | plain => cases h
  | case g vs =>
    obtain ⟨cs, ts, e, m, a⟩ := h
    cases e
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases vs with
      | nil => exact ⟨_, .head _, rfl, trivial⟩
      | cons => exact a.elim
    · match vs, a with
      | [v], _ => exact ⟨_, .tail _ (.head _), rfl, by simp [Takes], trivial⟩

theorem chain_met : ∃ p ∈ [Pat.tag end_ [], .tag link [.any]], Takes p (.case link [.case end_ []]) :=
  chain ⟨_, _, rfl, .tail _ (.head _), ⟨_, _, rfl, .head _, trivial⟩, trivial⟩
met chain by chain_met

end Basis.Match
