module

public import Types.Dec.Wf
public import Types.Proof.Dec.Shape
public import Types.Proof.Dec.Meet
import all Types.Spec.Meet
import all Types.Spec.Wf
import all Types.Dec.Wf

public section

namespace Types

variable {H : Hier} {Δ : Env} {t : Ty}

private theorem argsMeet_iff (wf : Shaped H) (w : t ≠ .void → ShapedTy H Δ t) :
    argsMeet H Δ t = true ↔ ArgsMeet H Δ t := by
  by_cases ne : t = .void
  · subst t; exact iff_of_true rfl trivial
  cases w ne with
  | cls d l a | iface d l a | struct_ d l a | enum_ d l a =>
    simp only [argsMeet, ArgsMeet, Bool.or_eq_true, List.isEmpty_iff, Option.all_eq_true,
      satisfies_iff wf Δ _ _ a]
    apply or_iff_right_of_imp
    rintro rfl e he
    rw [d] at he
    cases he
    exact ⟨l, by simp⟩
  | packedScene => exact sub_iff wf Δ _ _
  | _ => exact iff_of_true rfl trivial

/-- A function, task or settled task can have a void result among its children. -/
private theorem shaped_child {c : Ty} (w : t ≠ .void → ShapedTy H Δ t) (m : c ∈ t.children)
    (ne : c ≠ .void) : ShapedTy H Δ c := by
  have n : t ≠ .void := by rintro rfl; cases m
  cases w n <;> simp [TyN.children] at m <;> grind

private theorem allArgsMeet_iff (wf : Shaped H) (w : t ≠ .void → ShapedTy H Δ t) :
    allArgsMeet H Δ t = true ↔ ∀ u, Occurs u t → ArgsMeet H Δ u := by
  induction t using allArgsMeet.induct with
  | case1 t ih =>
    have child (c : {c // c ∈ t.children}) := ih c (shaped_child w c.property)
    rw [allArgsMeet, Bool.and_eq_true, argsMeet_iff wf w]
    simp only [List.all_eq_true, List.mem_attach, true_implies, child]
    constructor
    · rintro ⟨a, rest⟩ u o
      cases o with
      | self => exact a
      | child m r => exact rest ⟨_, m⟩ u r
    · intro a
      exact ⟨a _ .self, fun c u r => a u (.child c.property r)⟩

theorem wfTy_iff (wf : Shaped H) (Δ : Env) (t : Ty) :
    wfTy H Δ t = true ↔ WfTy H Δ t := by
  rw [wfTy, Bool.and_eq_true, shapedTy_iff]
  exact ⟨fun ⟨s, a⟩ => ⟨s, (allArgsMeet_iff wf (fun _ => s)).mp a⟩,
    fun w => ⟨w.shaped, (allArgsMeet_iff wf (fun _ => w.shaped)).mpr w.args⟩⟩

private theorem BasesMeet.symm {s : Ty} (h : BasesMeet H Δ s t) : BasesMeet H Δ t s :=
  ⟨fun a b c d x y => Or.symm (h.1 c d a b y x),
   fun a b c d x y => Or.symm (h.2 c d a b y x)⟩

private theorem CanMeet.symm {s : Ty} (h : CanMeet H Δ s t) : CanMeet H Δ t s := by
  rcases h with h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  refine .inr (.inr ⟨⟨h.bases.1.symm, fun r q x y => (h.bases.2 q r y x).symm⟩,
    fun n u m i as k d => h.fixed n u m i as k d.symm, ?_⟩)
  intro n u m v k a b i fixed
  obtain ⟨ks, one, mem⟩ := h.open_ n v k u m b a i.symm (fun w j d => fixed w j d.symm)
  exact ⟨ks, one, fun q => by rw [mem]; simp only [or_comm]⟩

private theorem bounds_iff (wf : Shaped H) (seen : Array Upper) (us : List Upper) :
    wfEnv.bounds H Δ seen us = true ↔
      ∀ u ∈ us, WfTy H Δ u.ty ∧ ∀ v, v ∈ seen ∨ v ∈ us → CanMeet H Δ v.ty u.ty := by
  induction us generalizing seen with
  | nil => simp [wfEnv.bounds]
  | cons u us ih =>
    rw [List.forall_mem_cons]
    simp only [wfEnv.bounds, Bool.and_eq_true, wfTy_iff wf, Array.all_eq_true_iff_forall_mem,
      canMeet_iff wf, ih, List.mem_cons, Array.mem_push, or_assoc]
    constructor
    · rintro ⟨⟨w, m⟩, rest⟩
      refine ⟨⟨w, ?_⟩, rest⟩
      rintro v (h | rfl | h)
      · exact m v h
      · exact .inl (.refl _)
      · exact ((rest v h).2 u (.inr (.inl rfl))).symm
    · rintro ⟨⟨w, m⟩, rest⟩
      exact ⟨⟨w, fun v h => m v (.inl h)⟩, rest⟩

theorem wfEnv_iff (wf : Shaped H) (Δ : Env) :
    wfEnv H Δ = true ↔ WfEnv H Δ := by
  simp only [wfEnv, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bounds_iff wf,
    Array.not_mem_empty, false_or]
  constructor
  · rintro ⟨ids, b⟩
    have w := fun p hp u hu => (b p hp u hu).1
    exact ⟨⟨ids, fun p hp u hu => (w p hp u hu).shaped⟩, w,
      fun p hp u hu v hv => (b p hp v hv).2 u hu⟩
  · intro w
    exact ⟨w.shaped.ids, fun p hp u hu => ⟨w.uppers p hp u hu, fun v hv => w.meet p hp v hv u hu⟩⟩

end Types
