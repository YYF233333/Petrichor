module

public import Types.Proof.Steps
import all Types.Normal
import all Types.Spec.Meet

public section

/-
The rules for common bounds (03:45-46) are not too strict: whenever some type
lies below, or above, all types of a list, they say so. They look at bases
only, so they may accept a list that has no bound.
-/

namespace Types

/-! ## What lies above and below a type of a given shape -/

/-- The signature of a function type. -/
@[expose] def Ty.sig : Ty → FuncSig
  | .func a ps qs r t => ⟨a, ps, qs, r, t⟩
  | _ => default

/-- `F` stands for `G`, on signatures. -/
structure SigKeeps (H : Hier) (Δ : Env) (F G : FuncSig) : Prop where
  async   : F.async = G.async
  accepts : ∀ n, G.Accepts n → F.Accepts n
  params  : ∀ i p q, G.at i = some q → F.at i = some p → Keeps H Δ q p
  ret     : Keeps H Δ F.ret G.ret

theorem SigKeeps.refl {H : Hier} {Δ : Env} (F : FuncSig) : SigKeeps H Δ F F :=
  ⟨rfl, fun _ => id, fun i p q e e' => by cases e.symm.trans e'; exact .refl _, .refl _⟩

theorem keeps_func_left {H : Hier} {Δ : Env} {F : FuncSig} {t : Ty} (h : Keeps H Δ F.raw t) :
    t = t.sig.raw ∧ SigKeeps H Δ F t.sig := by
  unfold FuncSig.raw at h
  cases h with
  | sub h =>
    have e := h.head.resolve_right id
    subst e
    exact ⟨rfl, .refl F⟩
  | func acc p r => exact ⟨rfl, rfl, acc, p, r⟩

theorem keeps_func_right {H : Hier} {Δ : Env} {G : FuncSig} {t : Ty} (h : Keeps H Δ t G.raw) :
    t = t.sig.raw ∧ SigKeeps H Δ t.sig G := by
  unfold FuncSig.raw at h
  cases h with
  | sub h =>
    have e := h.tail.resolve_right id
    subst e
    exact ⟨rfl, .refl G⟩
  | func acc p r => exact ⟨rfl, rfl, acc, p, r⟩

theorem option_left {H : Hier} {Δ : Env} {s t : Ty} (h : Keeps H Δ (.option s) t) :
    ∃ u, t = .option u ∧ Keeps H Δ s u := by
  cases h with
  | sub h => exact ⟨s, (h.head.resolve_right id).symm, .refl _⟩
  | option h => exact ⟨_, rfl, h⟩

theorem option_right {H : Hier} {Δ : Env} {s t : Ty} (h : Keeps H Δ t (.option s)) :
    ∃ u, t = .option u ∧ Keeps H Δ u s := by
  cases h with
  | sub h => exact ⟨s, h.tail.resolve_right id, .refl _⟩
  | option h => exact ⟨_, rfl, h⟩

theorem task_left {H : Hier} {Δ : Env} {s t : Ty} (h : Keeps H Δ (.task s) t) :
    ∃ u, t = .task u ∧ Keeps H Δ s u := by
  cases h with
  | sub h => exact ⟨s, (h.head.resolve_right id).symm, .refl _⟩
  | task h => exact ⟨_, rfl, h⟩

theorem task_right {H : Hier} {Δ : Env} {s t : Ty} (h : Keeps H Δ t (.task s)) :
    ∃ u, t = .task u ∧ Keeps H Δ u s := by
  cases h with
  | sub h => exact ⟨s, h.tail.resolve_right id, .refl _⟩
  | task h => exact ⟨_, rfl, h⟩

theorem settled_left {H : Hier} {Δ : Env} {s t : Ty} (h : Keeps H Δ (.settled s) t) :
    ∃ u, t = .settled u ∧ Keeps H Δ s u := by
  cases h with
  | sub h => exact ⟨s, (h.head.resolve_right id).symm, .refl _⟩
  | settled h => exact ⟨_, rfl, h⟩

theorem settled_right {H : Hier} {Δ : Env} {s t : Ty} (h : Keeps H Δ t (.settled s)) :
    ∃ u, t = .settled u ∧ Keeps H Δ u s := by
  cases h with
  | sub h => exact ⟨s, h.tail.resolve_right id, .refl _⟩
  | settled h => exact ⟨_, rfl, h⟩

theorem result_left {H : Hier} {Δ : Env} {s t u : Ty} (h : Keeps H Δ (.result s t) u) :
    ∃ v : Ty × Ty, u = .result v.1 v.2 ∧ Keeps H Δ s v.1 ∧ Keeps H Δ t v.2 := by
  cases h with
  | sub h => exact ⟨(s, t), (h.head.resolve_right id).symm, .refl _, .refl _⟩
  | result h h' => exact ⟨(_, _), rfl, h, h'⟩

theorem result_right {H : Hier} {Δ : Env} {s t u : Ty} (h : Keeps H Δ u (.result s t)) :
    ∃ v : Ty × Ty, u = .result v.1 v.2 ∧ Keeps H Δ v.1 s ∧ Keeps H Δ v.2 t := by
  cases h with
  | sub h => exact ⟨(s, t), h.tail.resolve_right id, .refl _, .refl _⟩
  | result h h' => exact ⟨(_, _), rfl, h, h'⟩

theorem below_scene {H : Hier} {Δ : Env} {s t : Ty} (h : Sub H Δ s t) :
    ∀ r, t = .packedScene r → ∃ a, s = .packedScene a ∧ Sub H Δ a r := by
  induction h with
  | refl => intro r e; exact ⟨r, e, .refl _⟩
  | trans _ _ h₁ h₂ =>
    intro r e
    obtain ⟨b, e, k⟩ := h₂ r e
    obtain ⟨a, e, k'⟩ := h₁ b e
    exact ⟨a, e, k'.trans k⟩
  | scene h _ => rintro _ ⟨⟩; exact ⟨_, rfl, h⟩
  | base => intro r e; rw [subst_class_app] at e; cases e
  | implements | parent => intro r e; rw [subst_iface_app] at e; cases e
  | object | bareScene => intro r e; cases e
  | param => rename_i u _ _; intro r e; cases u <;> cases e

@[expose] def Ty.isFixed : Ty → Bool
  | .void | .variant | .builtin _ | .struct_ .. | .enum_ .. | .array _ | .dict .. | .signal ..
  | .record .. => true
  | _ => false

theorem fixed_left {H : Hier} {Δ : Env} {s t : Ty} (f : s.isFixed = true) (h : Keeps H Δ s t) :
    t = s := by
  cases h with
  | sub h => exact (h.head.resolve_right (by cases s <;> simp [Ty.isFixed, IsObject] at *)).symm
  | _ => simp [Ty.isFixed] at f

theorem fixed_right {H : Hier} {Δ : Env} {s t : Ty} (f : s.isFixed = true) (h : Keeps H Δ t s) :
    t = s := by
  cases h with
  | sub h => exact h.tail.resolve_right (by cases s <;> simp [Ty.isFixed, IsObject] at *)
  | _ => simp [Ty.isFixed] at f

end Types
