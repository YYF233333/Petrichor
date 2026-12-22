import Migrate.Solve

/-
Proofs about Migrate/Solve.lean are not written yet: problem P47. What stands
here is a step towards them.
-/

namespace Migrate
open Types

/-- A class and another class type have a least class type above both, found by
going up from the first. A scene as the first is open (`below_scene`). -/
theorem least_class {H : Hier} (wf : Shaped H) {b : Ty} (wb : ShapedTy H [] b) (cb : b.isClass = true) :
    ∀ a : Ty, ShapedTy H [] a → a.isClass = true → (∃ c as, a = .cls c as) →
      ∃ m, m.isClass = true ∧ Sub H [] a m ∧ Sub H [] b m ∧
        ∀ u, u.isClass = true → Sub H [] a u → Sub H [] b u → Sub H [] m u := by
  have env : ShapedEnv H [] := ⟨by simp, by simp⟩
  have top {s : Ty} (w : ShapedTy H [] s) (c : s.isClass = true) : Sub H [] s H.object := by
    cases s <;> simp [TyN.isClass] at c
    · exact cls_below_object wf env _ w ⟨_, _, rfl⟩
    · exact (Sub.bareScene _).trans (wf.scene.trans (wf.resource.trans wf.refCounted))
  intro a
  induction a using (Lower.wf H).induction with
  | _ a ih =>
    rintro w ca ⟨c, as, rfl⟩
    by_cases h : Sub H [] b (.cls c as)
    · exact ⟨_, rfl, .refl _, h, fun u _ k _ => k⟩
    cases w with
    | @cls _ e _ hc l ws =>
      cases hb : e.base with
      | none =>
        have := (wf.classes _ _ hc).root.mp hb
        subst this
        have : as = [] := by
          rw [((wf.classes _ _ hc).engine _ rfl).1] at l
          exact List.eq_nil_of_length_eq_zero l
        subst this
        exact absurd (top wb cb) h
      | some d =>
        have up : Up H [] (.cls c as) _ := .base hc l hb
        obtain ⟨m, cm, k, k', least⟩ := ih _ (up.lower wf) (up.shaped wf env (.cls hc l ws))
          (by rw [subst_class_app]; rfl) ⟨_, _, subst_class_app _ _⟩
        refine ⟨m, cm, up.sub.trans k, k', fun u cu ku ku' => ?_⟩
        rcases ku.first with e' | ⟨t, u', k₂⟩ | ⟨_, _, e', _⟩
        · subst e'; exact absurd ku' h
        · cases u' with
          | base e' _ b' => cases hc.symm.trans e'; cases hb.symm.trans b'; exact least u cu k₂ ku'
          | implements =>
            cases u <;> simp [TyN.isClass] at cu
            · rw [above_iface wf _ ⟨_, _, subst_iface_app _ _⟩ k₂]
              exact top (k'.shaped wf env wb) cm
            · obtain ⟨_, e, _⟩ := below_scene k₂ _ rfl
              rw [subst_iface_app] at e; cases e
        · cases e'

end Migrate
