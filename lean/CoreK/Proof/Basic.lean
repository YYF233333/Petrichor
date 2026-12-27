/-
Lemmas about the checker's combinators, holdings lists and environments.
-/
module

public import CoreK.Semantics
import all CoreK.Check
import all CoreK.Semantics

public section

namespace CoreK

/-! ## Except and the checker combinators -/

@[simp] theorem Except.bind_ok_iff {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem Except.bind_unit_ok {ε β : Type} {x : Except ε Unit} {f : Unit → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ x = .ok () ∧ f () = .ok b := by
  cases x <;> simp [bind, Except.bind]

@[simp] theorem Except.pure_ok_iff {ε α : Type} {a b : α} :
    (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

@[simp] theorem req_ok {c : Bool} {w : Where} {r : Rule} {code : String} {d : Unit → String} :
    req c w r code d = .ok () ↔ c = true := by
  unfold req fail; cases c <;> simp

@[simp] theorem fail_ne_ok {α : Type} {w : Where} {r : Rule} {code : String} {d : Unit → String} {a : α} :
    fail w r code d ≠ .ok a := by
  simp [fail]

private theorem forIdx_go_ok {ε : Type} {n : Nat} {f : Nat → Except ε Unit} :
    ∀ k i, n - i = k → forIdx.go n f i = .ok () → ∀ j, i ≤ j → j < n → f j = .ok () := by
  intro k
  induction k with
  | zero => intro i hk _ j hij hjn; omega
  | succ k ih =>
    intro i hk h j hij hjn
    rw [forIdx.go] at h
    have hi : i < n := by omega
    simp only [hi, ite_true] at h
    split at h
    · rename_i heq
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact heq
      · exact ih (i + 1) (by omega) h j hlt hjn
    · cases h

theorem forIdx_ok {ε : Type} {n : Nat} {f : Nat → Except ε Unit} (h : forIdx n f = .ok ()) :
    ∀ j, j < n → f j = .ok () :=
  fun j hj => forIdx_go_ok (n - 0) 0 rfl h j (Nat.zero_le _) hj

theorem firstDup_none {α : Type} [BEq α] [LawfulBEq α] : ∀ {ks : List α}, firstDup ks = none → ks.Nodup
  | [], _ => List.nodup_nil
  | k :: ks, h => by
    rw [firstDup] at h
    split at h
    · cases h
    · rename_i hc
      exact List.nodup_cons.mpr ⟨by simpa using hc, firstDup_none h⟩

theorem reqKeys_ok {α : Type} [BEq α] [LawfulBEq α] {w : Where} {table : String} {name : α → String} {ks : List α}
    (h : reqKeys w table name ks = .ok ()) : ks.Nodup := by
  unfold reqKeys at h
  split at h
  · cases h
  · exact firstDup_none ‹_›

/-! ## Holdings -/

@[expose] def flat (env : Env) (S : List VarId) : List Value :=
  S.flatMap fun x => ((env.get x).map Value.tokens).getD []

theorem flat_append (env : Env) (a b : List VarId) : flat env (a ++ b) = flat env a ++ flat env b := by
  simp [flat, List.flatMap_append]

theorem flat_perm {env : Env} {a b : List VarId} (h : a.Perm b) : (flat env a).Perm (flat env b) :=
  List.Perm.flatMap_right _ h

theorem flat_congr {env env' : Env} {S : List VarId} (h : ∀ x ∈ S, env'.get x = env.get x) :
    flat env' S = flat env S := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    simp only [flat, List.flatMap_cons] at *
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem eraseAll_append (h : List Value) (a b : List Value) :
    eraseAll h (a ++ b) = (eraseAll h a).bind (eraseAll · b) := by
  induction a generalizing h with
  | nil => simp [eraseAll]
  | cons o os ih =>
    simp only [List.cons_append, eraseAll]
    split <;> simp [ih]

/-- Removing the ids `l` from a list that holds them (up to order) succeeds. -/
theorem eraseAll_perm {h : List Value} {l r : List Value} (hp : h.Perm (l ++ r)) :
    ∃ h', eraseAll h l = some h' ∧ h'.Perm r := by
  induction l generalizing h with
  | nil => exact ⟨h, by simp [eraseAll], by simpa using hp⟩
  | cons o os ih =>
    have hm : o ∈ h := hp.mem_iff.mpr (by simp)
    have h1 : (h.erase o).Perm (os ++ r) := by
      have := (List.perm_cons_erase hm).symm.trans hp
      exact this.cons_inv
    obtain ⟨h', e, p'⟩ := ih h1
    refine ⟨h', ?_, p'⟩
    simp [eraseAll, hm, e]

theorem takeAll_spec {env : Env} :
    ∀ {S S' : List VarId} {as : List Atom} {ws : List Value} {held : List Value},
      held.Perm (flat env S) → takeAll S as = some S' → evalAtoms env as = some ws →
      ∃ h', eraseAll held (ws.flatMap Value.tokens) = some h' ∧ h'.Perm (flat env S') ∧
        (∀ y ∈ S', y ∈ S) := by
  intro S S' as
  induction as generalizing S with
  | nil =>
    intro ws held hp ht he
    simp [takeAll] at ht; subst ht
    simp [evalAtoms] at he; subst he
    exact ⟨held, by simp [eraseAll], hp, fun _ h => h⟩
  | cons a as ih =>
    intro ws held hp ht he
    cases a with
    | lit l => simp [takeAll] at ht
    | var x =>
      simp only [takeAll] at ht
      split at ht
      · rename_i hc
        have hx : x ∈ S := List.contains_iff_mem.mp hc
        simp only [evalAtoms, evalAtom] at he
        cases hv : env.get x with
        | none => simp [hv] at he
        | some v =>
          cases hvs : evalAtoms env as with
          | none => simp [hv, hvs] at he
          | some vs =>
            simp [hv, hvs] at he
            subst he
            have hperm : (flat env S).Perm (v.tokens ++ flat env (S.erase x)) := by
              have := flat_perm (env := env) (List.perm_cons_erase hx)
              simpa [flat, hv] using this
            obtain ⟨h1, e1, p1⟩ := eraseAll_perm (hp.trans hperm)
            obtain ⟨h2, e2, p2, sub⟩ := ih p1 ht hvs
            refine ⟨h2, ?_, p2, fun y hy => List.mem_of_mem_erase (sub y hy)⟩
            simp [List.flatMap_cons, eraseAll_append, e1, e2]
      · simp at ht

/-! ## Environments -/

theorem Env.get_set_ne {env : Env} {x y : VarId} {v : Value} (h : y ≠ x) :
    Env.get (env.setIfInBounds x.toNat (some v)) y = env.get y := by
  have : x.toNat ≠ y.toNat := fun e => h (UInt32.toNat_inj.mp e).symm
  simp [Env.get, this]

theorem Env.get_set_eq {env : Env} {x : VarId} {v : Value} (h : x.toNat < env.size) :
    Env.get (env.setIfInBounds x.toNat (some v)) x = some v := by
  simp [Env.get, h]

@[simp] theorem Env.size_bind (env : Env) (xs : List VarId) (vs : List Value) :
    (Env.bind env xs vs).size = env.size := by
  induction xs generalizing env vs with
  | nil => simp [Env.bind]
  | cons x xs ih => cases vs <;> simp [Env.bind, ih]

theorem Env.get_bind_not_mem {env : Env} {xs : List VarId} {vs : List Value} {y : VarId} (h : y ∉ xs) :
    (Env.bind env xs vs).get y = env.get y := by
  induction xs generalizing env vs with
  | nil => simp [Env.bind]
  | cons x xs ih =>
    cases vs with
    | nil => simp [Env.bind]
    | cons v vs =>
      simp only [List.mem_cons, not_or] at h
      simp only [Env.bind]
      rw [ih h.2, Env.get_set_ne h.1]

/-- The value bound to the `k`-th name, when no other position names it. -/
theorem Env.get_bind_at {env : Env} {xs : List VarId} {vs : List Value} {k : Nat}
    (hk : k < xs.length) (hkv : k < vs.length) (hin : ∀ x ∈ xs, x.toNat < env.size)
    (huniq : ∀ j (hj : j < xs.length), xs[j] = xs[k] → j = k) :
    (Env.bind env xs vs).get xs[k] = some vs[k] := by
  induction xs generalizing env vs k with
  | nil => simp at hk
  | cons x xs ih =>
    cases vs with
    | nil => simp at hkv
    | cons v vs =>
      simp only [Env.bind]
      cases k with
      | zero =>
        have hnot : x ∉ xs := by
          intro hm
          obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hm
          have := huniq (j + 1) (by simp; omega) (by simpa using hjx)
          omega
        simp only [List.getElem_cons_zero]
        rw [Env.get_bind_not_mem hnot, Env.get_set_eq (hin x (by simp))]
      | succ k =>
        simp only [List.getElem_cons_succ]
        apply ih (by simpa using hk) (by simpa using hkv)
        · intro y hy
          simp only [Array.size_setIfInBounds]
          exact hin y (by simp [hy])
        · intro j hj e
          have := huniq (j + 1) (by simp; omega) (by simpa using e)
          omega

theorem eraseDups_sublist_nodup {α : Type} [BEq α] [LawfulBEq α] (ls : List α) :
    ls.eraseDups.Sublist ls ∧ ls.eraseDups.Nodup := by
  match ls with
  | [] => simp
  | a :: as =>
    have : (as.filter fun b => !(b == a)).length < as.length + 1 :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    obtain ⟨hs, hn⟩ := eraseDups_sublist_nodup (as.filter fun b => !(b == a))
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨(hs.trans List.filter_sublist).cons_cons a, by simp [List.mem_eraseDups], hn⟩
termination_by ls.length

end CoreK
