/-
Release order of the lowering's cleanups.

Every cleanup the lowering emits releases its list `todo` front to back
(`gen` on `clean (x :: todo) next` releases `x`, then continues with `todo`).
These lemmas say what that list is: the holdings the exit releases, last
established first. Holdings the exit keeps (a scope's results, which move to
the enclosing scope, and the values the `ok` exit gives) are not in it, and
may have been established after some that are released.
-/
module

public import CoreE.Lower
import all CoreE.Lower

public section

namespace CoreE
open CoreK

theorem leaveToS_todo (held : List (Nat × VarId)) (d : Nat) (keep : List VarId) :
    (leaveToS held d keep).2 =
      ((held.filter fun (l, x) => d < l && !keep.contains x).map (·.2)).reverse := by
  unfold leaveToS
  simp only [List.filter_map, List.map_map]
  have h1 : ((fun p : Nat × VarId => p.2) ∘ fun (p : Nat × VarId) =>
      if d < p.1 && keep.contains p.2 then (d, p.2) else (p.1, p.2)) = (·.2) := by
    funext ⟨l, x⟩; simp only [Function.comp]; split <;> rfl
  have h2 : ((fun p : Nat × VarId => decide (d < p.1)) ∘ fun (p : Nat × VarId) =>
      if d < p.1 && keep.contains p.2 then (d, p.2) else (p.1, p.2)) =
      (fun p : Nat × VarId => d < p.1 && !keep.contains p.2) := by
    funext ⟨l, x⟩
    simp only [Function.comp]
    by_cases hl : d < l <;> by_cases hx : x ∈ keep <;> simp [hl, hx]
  rw [h1, h2]

/-- An exit from an entry entered by `call` releases what it does not give,
last established first (all of it on an error or a stop); a final entry
releases nothing and hands it on in establishment order. -/
theorem exitBy_ctl (cx : LCx) (c : Cfg) (k : ExitKind) (as : List Atom) (rest : List (Nat × VarId)) :
    (exitBy cx c k as rest).ctl = if cx.c.final then .clean [] (.exit k as (rest.map (·.2)))
      else .clean (rest.map (·.2)).reverse (.exit k as []) := by
  unfold exitBy; split <;> rfl

/-- `return` releases every holding except those its `ok` exit gives, last
established first. -/
theorem takeS_sublist {held rest : List (Nat × VarId)} {as : List Atom} {pos : List UInt32}
    (h : takeS held as pos = some rest) : rest.Sublist held := by
  unfold takeS at h
  induction pos generalizing held with
  | nil => simp at h; subst h; exact List.Sublist.refl _
  | cons k ks ih =>
    simp only [List.foldlM_cons] at h
    match hk : (as[k.toNat]? : Option Atom) with
    | some (.var x) =>
      rw [hk] at h
      by_cases hx : held.any (·.2 == x)
      · simp only [hx, ite_true, Option.bind_eq_bind, Option.bind_some] at h
        exact (ih h).trans (List.filter_sublist)
      · simp [hx] at h
    | some (.lit _) => rw [hk] at h; simp at h
    | none => rw [hk] at h; simp at h

end CoreE
