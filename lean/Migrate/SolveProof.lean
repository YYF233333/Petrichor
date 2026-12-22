import Migrate.Solve
import Types.Proof.Bounds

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

/-! ## The least type of several values, one at a time -/

theorem hasFunc_object {t : Ty} (o : IsObject [] t) : hasFunc t = false := by
  cases t <;> first | rfl | exact o.elim

theorem Takes.trans {H : Hier} {a b c : Ty} (h : Takes H b a) (h' : Takes H c b) : Takes H c a := by
  cases h with
  | keeps k f =>
    cases h' with
    | keeps k' f' =>
      refine .keeps (k.trans k') fun x => ?_
      have e := f x
      subst e
      exact f' x
    | nullable o l =>
      have k := k.sub_of_object o
      exact .nullable (k.head.elim (fun e => e ▸ o) id) (k.trans l)
    | @bare l _ h n =>
      have : a = b := by
        cases l <;> cases b <;> simp [Kind.holds] at h <;>
          cases k with | sub k => exact k.tail.resolve_right (by simp [IsObject])
      subst this
      exact .bare h n
  | @nullable _ t o l =>
    have ot : IsObject [] t := l.tail.elim (fun e => e ▸ o) id
    cases h' with
    | keeps k' _ =>
      obtain ⟨u, rfl, k⟩ := option_left k'
      exact .nullable o (l.trans (k.sub_of_object' ot))
    | nullable o' => exact o'.elim
    | @bare l _ h => cases l <;> cases h
  | bare h n => rw [bare_takes h']; exact .bare h n

/-- `t` may be written at `p` and takes every type of `S`. -/
def Over (H : Hier) (p : Part) (S : Ty → Prop) (t : Ty) : Prop :=
  Fits H p t ∧ ∀ s, S s → Takes H t s

/-- What takes all of `S` and `a` is what takes `a` and the least type for `S`. So
the least type of a list of values is found one value at a time, and there is
none as soon as there is none for two. -/
theorem over_step {H : Hier} {p : Part} {S : Ty → Prop} {t a u : Ty} (h : Over H p S t)
    (least : ∀ u, Over H p S u → Takes H u t) :
    Over H p (fun s => S s ∨ s = a) u ↔ Over H p (fun s => s = t ∨ s = a) u := by
  constructor
  · rintro ⟨f, k⟩
    refine ⟨f, ?_⟩
    rintro s (rfl | rfl)
    · exact least u ⟨f, fun s m => k s (.inl m)⟩
    · exact k _ (.inr rfl)
  · rintro ⟨f, k⟩
    refine ⟨f, ?_⟩
    rintro s (m | rfl)
    · exact (h.2 s m).trans (k t (.inl rfl))
    · exact k _ (.inr rfl)

/-- With a `null` beside objects, the least type becomes nullable. -/
theorem null_beside {H : Hier} {t o : Ty} (ot : IsObject [] t) (h : Takes H (.option o) t) :
    Takes H (.option o) (.option t) := by
  generalize e : (.option o : Ty) = u at h
  cases h with
  | keeps k =>
    subst e
    exact ((k.sub_of_object' ot).tail.elim (fun e => e ▸ ot) id).elim
  | nullable _ l => cases e; exact .keeps (.option (.sub l)) (by simp [hasFunc, hasFunc_object ot])
  | @bare k => cases k <;> cases e

end Migrate
