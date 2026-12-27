module

public import Types.Spec.Names
public import Types.Proof.Steps
import all Types.Spec.Names
import all Types.Normal

public section

/-
What `Hier.named` does to types: nothing. The view that sources form has the
type they form, and a view goes up as its type does.
-/

namespace Types

theorem unnamed_ty (H : Hier) (Δ : Env) {t : Ty} (w : ShapedTy H Δ t) : (Ty.unnamed t).ty = t := by
  have void_or {t : Ty} (h : t ≠ .void → (Ty.unnamed t).ty = t) : (Ty.unnamed t).ty = t := by
    by_cases e : t = .void
    · subst e; rfl
    · exact h e
  have list {ts : List Ty} (h : ∀ t ∈ ts, (Ty.unnamed t).ty = t) : TyN.tys (Ty.unnameds ts) = ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [Ty.unnameds, TyN.tys]
      rw [h t (.head _), ih fun t m => h t (.tail _ m)]
  induction w with
  | func _ _ _ _ n h₁ h₂ h₃ h₄ =>
    rename_i r _ _ _ _ _
    simp only [Ty.unnamed, TyN.ty]
    rw [list h₁, list h₂, void_or h₄]
    cases r with
    | none => rfl
    | some r =>
      simp only [Ty.unnamed?, TyN.ty?, h₃ r rfl, Ty.mkFunc]
      rw [dropTail_of_getLast r _ (n rfl)]
  | task _ h | settled _ h => simp only [Ty.unnamed, TyN.ty]; rw [void_or h]
  | cls _ _ _ h | iface _ _ _ h | struct_ _ _ _ h | enum_ _ _ _ h | signal _ h | record _ _ _ _ h =>
    simp only [Ty.unnamed, TyN.ty]; rw [list h]
  | option _ h | array _ h | packedScene _ h => simp only [Ty.unnamed, TyN.ty]; rw [h]
  | dict _ _ h h' | result _ _ h h' => simp only [Ty.unnamed, TyN.ty]; rw [h, h']
  | _ => rfl

theorem named_ty (H : Hier) (Δ : Env) {t : Ty} (w : ShapedTy H Δ t) :
    ∀ vs, (H.named vs t).ty = t := by
  have void_or {t : Ty} (h : t ≠ .void → ∀ vs, (H.named vs t).ty = t) (vs : List View) :
      (H.named vs t).ty = t := by
    by_cases e : t = .void
    · subst e; rfl
    · exact h e vs
  have children {ts : List Ty} (h : ∀ t ∈ ts, ∀ vs, (H.named vs t).ty = t) :
      ∀ vs i, TyN.tys (H.nameds vs i ts) = ts := by
    induction ts with
    | nil => intros; rfl
    | cons t ts ih =>
      intro vs i
      simp only [Hier.nameds, TyN.tys]
      rw [h t (.head _), ih fun t m => h t (.tail _ m)]
  have params {ts : List Ty} (h : ∀ t ∈ ts, ∀ vs, (H.named vs t).ty = t) :
      ∀ vs i, TyN.tys (H.namedAt vs i ts) = ts := by
    induction ts with
    | nil => intros; rfl
    | cons t ts ih =>
      intro vs i
      simp only [Hier.namedAt, TyN.tys]
      rw [h t (.head _), ih fun t m => h t (.tail _ m)]
  induction w with
  | func _ _ _ _ n h₁ h₂ h₃ h₄ =>
    intro vs
    rename_i r _ _ _ _ _
    simp only [Hier.named, TyN.ty]
    rw [params h₁, params h₂, void_or h₄]
    cases r with
    | none => rfl
    | some r =>
      simp only [Hier.namedRest, TyN.ty?, h₃ r rfl, Ty.mkFunc]
      rw [dropTail_of_getLast r _ (n rfl)]
  | task _ h | settled _ h => intro vs; simp only [Hier.named, TyN.ty]; rw [void_or h]
  | cls _ _ _ h | iface _ _ _ h | struct_ _ _ _ h | enum_ _ _ _ h | signal _ h | record _ _ _ _ h =>
    intro vs; simp only [Hier.named, TyN.ty]; rw [children h]
  | option _ h | array _ h | packedScene _ h => intro vs; simp only [Hier.named, TyN.ty]; rw [h]
  | dict _ _ h h' | result _ _ h h' => intro vs; simp only [Hier.named, TyN.ty]; rw [h, h']
  | engineEnum => intro vs; simp [Hier.named, Hier.nameds, TyN.ty, TyN.tys]
  | _ => intro vs; rfl

theorem Subst.of_ty (ps : List TypeParam) (args : List View) :
    (Subst.of ps args).ty = Subst.of ps (TyN.tys args) := by
  rw [TyN.tys_eq_map]
  simp only [Subst.of, Subst.ty, List.zip_map_right]
  rfl

/-- A view goes up one step as its type does. -/
theorem viewsUp_up {H : Hier} (wf : Shaped H) {Δ : Env} {v w : View} (s : ShapedTy H Δ v.ty)
    (h : w ∈ H.viewsUp v) : Up H Δ v.ty w.ty := by
  have up {ps : List TypeParam} {args : List View} {t : Ty} (st : ShapedTy H ps t) :
      ((Ty.unnamed t).subst (.of ps args)).ty = t.subst (.of ps (TyN.tys args)) := by
    rw [View.subst_ty, unnamed_ty H ps st, Subst.of_ty]
  cases v <;> simp only [Hier.viewsUp, List.not_mem_nil] at h
  · split at h
    · rename_i e he
      simp only [TyN.ty] at s ⊢
      cases s with
      | cls he' l _ =>
        cases he.symm.trans he'
        simp only [List.mem_append, List.mem_map, Option.mem_toList] at h
        rcases h with ⟨b, hb, rfl⟩ | ⟨i, hi, rfl⟩
        · rw [up ((wf.classes _ _ he).base b hb).1]
          exact .base he l hb
        · rw [up ((wf.classes _ _ he).ifaces i hi).1]
          exact .implements he l hi
    · cases h
  · split at h
    · rename_i e he
      simp only [TyN.ty] at s ⊢
      cases s with
      | iface he' l _ =>
        cases he.symm.trans he'
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
        rw [up ((wf.ifaces _ _ he).parents j hj).1]
        exact .parent he l hj
    · cases h

end Types
