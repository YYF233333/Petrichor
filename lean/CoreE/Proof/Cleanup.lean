/-
Cleanup in the lowering against cleanup in the semantics.

The lowering decides at compile time which holdings an exit releases and in
which order (`leaveToS`, `takeS`, `exitBy` on Core-K variables); the Core-E
machine decides at run time (`leaveTo`, `takeAt`, `exitAll` on holding tags).
When the two holding lists agree position by position (same levels, and a
renaming `σ` from tags to variables), and the values to keep agree, both pick
the same holdings in the same order, and leave agreeing lists behind.
-/
module

public import CoreE.Lower
public import CoreE.Proof.Order
import all CoreE.Semantics
import all CoreE.Lower

public section

namespace CoreE
open CoreK

/-- Two lists related position by position. -/
inductive LRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : LRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → LRel R as bs → LRel R (a :: as) (b :: bs)

/-- A Core-E holding and a static one stand for the same holding. -/
@[expose] def HoldRel (σ : Nat → VarId) (h : HoldE) (s : Nat × VarId) : Prop := h.level = s.1 ∧ σ h.tag = s.2

theorem LRel.map {α β γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop} {f : α → γ} {g : β → δ}
    (hf : ∀ a b, R a b → R' (f a) (g b)) : ∀ {l1 : List α} {l2 : List β}, LRel R l1 l2 → LRel R' (l1.map f) (l2.map g)
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (hf _ _ h) (LRel.map hf t)

theorem LRel.filter {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, R a b → p a = q b) : ∀ {l1 : List α} {l2 : List β}, LRel R l1 l2 → LRel R (l1.filter p) (l2.filter q)
  | _, _, .nil => .nil
  | _, _, @LRel.cons _ _ _ x y _ _ h t => by
    simp only [List.filter_cons, hpq x y h]
    split
    · exact .cons h (LRel.filter hpq t)
    · exact LRel.filter hpq t

theorem LRel.vars {σ : Nat → VarId} : ∀ {hE : List HoldE} {hS : List (Nat × VarId)},
    LRel (HoldRel σ) hE hS → (hE.map (·.tag)).map σ = hS.map (·.2)
  | _, _, .nil => rfl
  | _, _, .cons h t => by simp [LRel.vars t, h.2]

theorem leaveTo_rel {σ : Nat → VarId} {hE : List HoldE} {hS : List (Nat × VarId)} (d : Nat)
    {kT : List Nat} {kV : List VarId} (hr : LRel (HoldRel σ) hE hS)
    (hk : ∀ h s, HoldRel σ h s → kT.contains h.tag = kV.contains s.2) :
    LRel (HoldRel σ) (leaveTo hE d kT).1 (leaveToS hS d kV).1 ∧
      (leaveTo hE d kT).2.map σ = (leaveToS hS d kV).2 := by
  have h1 : LRel (HoldRel σ) (leaveTo hE d kT).1 (leaveToS hS d kV).1 := by
    unfold leaveTo leaveToS
    refine LRel.map (fun h s hhs => ?_) hr
    have hc := hk h s hhs
    obtain ⟨hl, ht⟩ := hhs
    by_cases hd : d < h.level
    · by_cases hx : kT.contains h.tag = true
      · have hs : (decide (d < s.1) && kV.contains s.2) = true := by rw [← hl, ← hc, hx]; simp [hd]
        have he : (decide (d < h.level) && kT.contains h.tag) = true := by rw [hx]; simp [hd]
        simp only [he, hs, ite_true]
        exact ⟨rfl, ht⟩
      · have hs : (decide (d < s.1) && kV.contains s.2) = false := by rw [← hc]; simp only [Bool.not_eq_true] at hx; rw [hx]; simp
        have he : (decide (d < h.level) && kT.contains h.tag) = false := by
          simp only [Bool.not_eq_true] at hx; rw [hx]; simp
        simp only [he, hs]
        exact ⟨hl, ht⟩
    · have hs : (decide (d < s.1) && kV.contains s.2) = false := by rw [← hl]; simp [hd]
      have he : (decide (d < h.level) && kT.contains h.tag) = false := by simp [hd]
      simp only [he, hs]
      exact ⟨hl, ht⟩
  refine ⟨h1, ?_⟩
  have h2 := LRel.filter (p := fun h : HoldE => decide (d < h.level)) (q := fun s : Nat × VarId => decide (d < s.1))
    (fun h s hhs => by simp [hhs.1]) h1
  have h3 := LRel.vars h2
  unfold leaveTo leaveToS at *
  simp only [List.map_reverse] at h3 ⊢
  rw [h3]

/-- Agreeing holding lists name the same holdings in the same order, so the
release order of an exit that releases all of them, last established first,
is the same on both sides. -/
theorem exitAll_rel {σ : Nat → VarId} {hE : List HoldE} {hS : List (Nat × VarId)}
    (hr : LRel (HoldRel σ) hE hS) : (hE.map (·.tag)).reverse.map σ = (hS.map (·.2)).reverse := by
  rw [List.map_reverse, LRel.vars hr]

/-- A Core-E value and the atom the lowering keeps for it agree on which
holding, if any, comes with them: a value whose tag is held is the variable
holding it, and a held variable's value carries that holding's tag. A literal is
kept by the program's image on both sides. -/
structure ValRel (σ : Nat → VarId) (hE : List HoldE) (hS : List (Nat × VarId)) (v : EV) (a : Atom) : Prop where
  tag : ∀ t, v.tag = some t → hE.any (·.tag == t) = true → a = .var (σ t)
  var : ∀ x, a = .var x → hS.any (·.2 == x) = true → ∃ t, v.tag = some t ∧ σ t = x ∧ hE.any (·.tag == t) = true
  image : ∀ l, a = .lit l → v.image = true ∨ v.v.tokens = []

/-- `σ` tells the holdings of `hE` apart. -/
@[expose] def Distinct (σ : Nat → VarId) (hE : List HoldE) : Prop :=
  ∀ h ∈ hE, ∀ h' ∈ hE, σ h.tag = σ h'.tag → h.tag = h'.tag

theorem LRel.any_tag {σ : Nat → VarId} {t : Nat} : ∀ {hE : List HoldE} {hS : List (Nat × VarId)},
    LRel (HoldRel σ) hE hS → hE.any (·.tag == t) = true → hS.any (·.2 == σ t) = true
  | _, _, .nil, h => by simp at h
  | _, _, @LRel.cons _ _ _ x y _ _ hxy tl, h => by
    simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at h ⊢
    rcases h with h | h
    · left; rw [← hxy.2, h]
    · right; simpa using LRel.any_tag tl (by simpa using h)

theorem LRel.any_var {σ : Nat → VarId} {x : VarId} : ∀ {hE : List HoldE} {hS : List (Nat × VarId)},
    LRel (HoldRel σ) hE hS → hS.any (·.2 == x) = true → ∃ h ∈ hE, σ h.tag = x
  | _, _, .nil, h => by simp at h
  | _, _, @LRel.cons _ _ _ a b _ _ hab tl, h => by
    simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self .., by rw [hab.2, h]⟩
    · obtain ⟨h', hm, he⟩ := LRel.any_var tl (by simpa using h)
      exact ⟨h', List.mem_cons_of_mem _ hm, he⟩

theorem LRel.filterMem {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool} :
    ∀ {l1 : List α} {l2 : List β}, LRel R l1 l2 → (∀ a ∈ l1, ∀ b, R a b → p a = q b) →
      LRel R (l1.filter p) (l2.filter q)
  | _, _, .nil, _ => .nil
  | _, _, @LRel.cons _ _ _ x y _ _ h t, hpq => by
    simp only [List.filter_cons, hpq x (List.mem_cons_self ..) y h]
    have ht := LRel.filterMem t (fun a ha b hab => hpq a (List.mem_cons_of_mem _ ha) b hab)
    split
    · exact .cons h ht
    · exact ht

/-- Removing one holding by tag and by variable keeps the lists agreeing. -/
theorem takeTag_rel {σ : Nat → VarId} {hE : List HoldE} {hS : List (Nat × VarId)} {t : Nat}
    (hr : LRel (HoldRel σ) hE hS) (hd : Distinct σ hE) (ht : hE.any (·.tag == t) = true) :
    LRel (HoldRel σ) (hE.filter (·.tag != t)) (hS.filter (·.2 != σ t)) := by
  obtain ⟨h0, hm0, he0⟩ : ∃ h0 ∈ hE, h0.tag = t := by simpa using ht
  refine LRel.filterMem hr (fun h hm s hhs => ?_)
  show (h.tag != t) = (s.2 != σ t)
  rw [← hhs.2]
  by_cases h1 : h.tag = t
  · rw [h1]; simp
  · have : σ h.tag ≠ σ t := fun e => h1 (he0 ▸ hd h hm h0 hm0 (he0 ▸ e))
    rw [bne_iff_ne.mpr h1, bne_iff_ne.mpr this]

/-- A cleanup of some of the holdings, last established first, releases each
held tag once. -/
theorem todo_sublist {held rem : List HoldE} (hu : (held.map (·.tag)).Nodup) (hs : rem.Sublist held) :
    ((rem.map (·.tag)).reverse).Nodup ∧ ∀ t ∈ (rem.map (·.tag)).reverse, held.any (·.tag == t) = true := by
  refine ⟨(List.reverse_perm _).symm.nodup_iff.mp (hu.sublist (hs.map _)), fun t ht => ?_⟩
  obtain ⟨h, hm, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
  exact List.any_eq_true.mpr ⟨h, hs.subset hm, by simp⟩

/-- The holdings a cleanup of `rem` releases, picked out of `held` by tag. -/
theorem todo_tokens {held rem : List HoldE} (hu : (held.map (·.tag)).Nodup) (hs : rem.Sublist held) :
    held.filter (((rem.map (·.tag)).reverse.contains ·.tag)) = rem := by
  induction hs with
  | slnil => rfl
  | @cons r l a hs ih =>
    rw [List.map_cons, List.nodup_cons] at hu
    have ha : ((r.map (·.tag)).reverse.contains a.tag) = false := by
      simpa using fun (h : HoldE) hr (e : h.tag = a.tag) => hu.1 (e ▸ List.mem_map_of_mem (hs.subset hr))
    rw [List.filter_cons, ha]
    exact ih hu.2
  | @cons_cons r l a hs ih =>
    rw [List.map_cons, List.nodup_cons] at hu
    have hne : ∀ h ∈ l, h.tag ≠ a.tag := fun h hh e => hu.1 (e ▸ List.mem_map_of_mem hh)
    have hl : l.filter (((a :: r).map (·.tag)).reverse.contains ·.tag) = r := by
      rw [List.filter_congr (q := ((r.map (·.tag)).reverse.contains ·.tag)) (fun h hh => by simp [hne h hh])]
      exact ih hu.2
    have hc : ((a :: r).map (·.tag)).reverse.contains a.tag = true := by simp
    simp only [List.filter_cons, hc, ↓reduceIte, hl]

@[simp] theorem EEnv.size_bind : ∀ (env : Array (Option EV)) (xs : List EVar) (vs : List EV),
    (EEnv.bind env xs vs).size = env.size
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl
  | env, x :: xs, v :: vs => by simp [EEnv.bind, EEnv.size_bind _ xs vs]

/-- Leaving scopes for a `jump` keeps every holding and releases each tag it
lists once. -/
theorem leaveTo_todo {held : List HoldE} (hu : (held.map (·.tag)).Nodup) (d : Nat) (keep : List Nat) :
    (leaveTo held d keep).2.Nodup ∧
      ∀ t ∈ (leaveTo held d keep).2, (leaveTo held d keep).1.any (·.tag == t) = true := by
  have hu' : ((leaveTo held d keep).1.map (·.tag)).Nodup := by
    have e : (leaveTo held d keep).1.map (·.tag) = held.map (·.tag) := by
      simp only [leaveTo, List.map_map]
      congr 1; funext h; simp only [Function.comp]; split <;> rfl
    rw [e]; exact hu
  exact todo_sublist hu' (List.filter_sublist)

/-- The `join` frame a jump finds defines its label. -/
theorem findJoin_mem {h : Label} : ∀ {k : List Frame} {defs : List (Label × List JParam × Expr)} {k' : List Frame},
    findJoin h k = some (defs, k') → h ∈ defs.map Prod.fst
  | [], _, _, e => by simp [findJoin] at e
  | f :: k, defs, k', e => by
    cases f with
    | join ds =>
      simp only [findJoin] at e
      split at e
      · rename_i hany
        cases e
        obtain ⟨d, hd, he⟩ := List.any_eq_true.mp hany
        exact List.mem_map.mpr ⟨d, hd, beq_iff_eq.mp he⟩
      · exact findJoin_mem e
    | _ => simp only [findJoin] at e; exact findJoin_mem e

end CoreE
