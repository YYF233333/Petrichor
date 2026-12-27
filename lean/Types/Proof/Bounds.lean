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

/-- A list whose items are all made by `f` is `f` of a list. -/
theorem map_of {α : Type} {f : α → Ty} {P : α → Prop} {ts : List Ty}
    (h : ∀ t ∈ ts, ∃ a, t = f a ∧ P a) : ∃ as : List α, ts = as.map f ∧ ∀ a ∈ as, P a := by
  induction ts with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons t ts ih =>
    obtain ⟨a, e, p⟩ := h t (.head _)
    obtain ⟨as, e', p'⟩ := ih fun t m => h t (.tail _ m)
    exact ⟨a :: as, by rw [e, e']; rfl, by simpa using ⟨p, p'⟩⟩

/-- Only a scene is below a scene with a root. -/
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

theorem sizeOf_at {s : FuncSig} {i : Nat} {t : Ty} (h : s.at i = some t) :
    sizeOf t < sizeOf s.raw := by
  unfold FuncSig.at at h
  unfold FuncSig.raw
  split at h
  · rename_i u e
    cases h
    rcases List.mem_append.mp (List.mem_of_getElem? e) with m | m <;>
      have := List.sizeOf_lt_of_mem m <;> simp <;> omega
  · simp [h]; omega

theorem shaped_at {H : Hier} {Δ : Env} {s : FuncSig} {i : Nat} {t : Ty} (w : ShapedTy H Δ s.raw)
    (h : s.at i = some t) : ShapedTy H Δ t := by
  unfold FuncSig.raw at w
  cases w with
  | func h₁ h₂ h₃ _ _ =>
    unfold FuncSig.at at h
    split at h
    · rename_i u e
      cases h
      rcases List.mem_append.mp (List.mem_of_getElem? e) with m | m
      · exact h₁ _ m
      · exact h₂ _ m
    · exact h₃ _ h

/-! ## The rules find every bound -/

/-- Shapes whose only bound is the type itself. -/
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

theorem bounds_complete {H : Hier} (wf : Shaped H) {Δ : Env} (hΔ : ShapedEnv H Δ)
    (ok : BasesOk H Δ) (m : Ty) : ∀ ts : List Ty, (m ≠ .void → ShapedTy H Δ m) →
      ((∀ t ∈ ts, Keeps H Δ m t) → HasLower H Δ ts) ∧
      ((∀ t ∈ ts, Keeps H Δ t m) → HasUpper H Δ ts) := by
  induction h : sizeOf m using Nat.strongRecOn generalizing m with
  | _ n ih =>
    subst h
    intro ts w
    by_cases fx : m.isFixed = true
    · exact ⟨fun h => .same m fun t mt => fixed_left fx (h t mt),
        fun h => .same m fun t mt => fixed_right fx (h t mt)⟩
    have w := w (by rintro rfl; exact fx rfl)
    by_cases o : IsObject Δ m
    · have up {t : Ty} (h : Keeps H Δ m t) : Sub H Δ m t := h.sub_of_object' o
      refine ⟨fun h => .objects (fun t mt => ?_) fun s ms t mt => ⟨?_, ?_⟩, fun h => .objects fun t mt => ?_⟩
      · exact (up (h t mt)).tail.elim (fun e => e ▸ o) id
      · exact (bases_line wf hΔ ok w).up (up (h s ms)) (up (h t mt))
      · intro r q er eq
        obtain ⟨a, e, k⟩ := below_scene (up (h s ms)) r er
        obtain ⟨b, e', k'⟩ := below_scene (up (h t mt)) q eq
        subst e
        cases e'
        cases w with
        | packedScene w => exact (bases_line wf hΔ ok w).up k k'
      · have := (h t mt).sub_of_object o
        exact this.head.elim (fun e => e ▸ o) id
    cases m with
    | option m =>
      cases w with | option w =>
      constructor
      · intro h
        obtain ⟨us, rfl, k⟩ := map_of fun t mt => option_left (h t mt)
        exact .option ((ih _ (by simp) m rfl us fun _ => w).1 k)
      · intro h
        obtain ⟨us, rfl, k⟩ := map_of fun t mt => option_right (h t mt)
        exact .option ((ih _ (by simp) m rfl us fun _ => w).2 k)
    | task m =>
      cases w with | task w =>
      constructor
      · intro h
        obtain ⟨us, rfl, k⟩ := map_of fun t mt => task_left (h t mt)
        exact .task ((ih _ (by simp) m rfl us w).1 k)
      · intro h
        obtain ⟨us, rfl, k⟩ := map_of fun t mt => task_right (h t mt)
        exact .task ((ih _ (by simp) m rfl us w).2 k)
    | settled m =>
      cases w with | settled w =>
      constructor
      · intro h
        obtain ⟨us, rfl, k⟩ := map_of fun t mt => settled_left (h t mt)
        exact .settled ((ih _ (by simp) m rfl us w).1 k)
      · intro h
        obtain ⟨us, rfl, k⟩ := map_of fun t mt => settled_right (h t mt)
        exact .settled ((ih _ (by simp) m rfl us w).2 k)
    | result a b =>
      cases w with | result wa wb =>
      constructor
      · intro h
        obtain ⟨us, rfl, k⟩ := map_of fun t mt => result_left (h t mt)
        exact .result
          ((ih _ (by simp; omega) a rfl _ fun _ => wa).1 (by simpa using fun x y m => (k _ m).1))
          ((ih _ (by simp; omega) b rfl _ fun _ => wb).1 (by simpa using fun x y m => (k _ m).2))
      · intro h
        obtain ⟨us, rfl, k⟩ := map_of fun t mt => result_right (h t mt)
        exact .result
          ((ih _ (by simp; omega) a rfl _ fun _ => wa).2 (by simpa using fun x y m => (k _ m).1))
          ((ih _ (by simp; omega) b rfl _ fun _ => wb).2 (by simpa using fun x y m => (k _ m).2))
    | func a ps qs r t =>
      let F : FuncSig := ⟨a, ps, qs, r, t⟩
      have w' : ShapedTy H Δ F.raw := w
      have wt : t ≠ .void → ShapedTy H Δ t := by cases w with | func _ _ _ h _ => exact h
      have small : sizeOf t < sizeOf F.raw := by simp only [F, FuncSig.raw]; simp; omega
      constructor
      · intro h
        obtain ⟨fs, rfl, k⟩ := map_of (f := FuncSig.raw) (P := SigKeeps H Δ F) fun t mt =>
          ⟨_, keeps_func_left (F := F) (h t mt)⟩
        refine .func a (fun f mf => (k f mf).async.symm) ?_ fun i => ?_
        · refine (ih _ small t rfl _ wt).1 fun u mu => ?_
          obtain ⟨f, mf, rfl⟩ := List.mem_map.mp mu
          exact (k f mf).ret
        · by_cases c : ∃ q, F.at i = some q
          · obtain ⟨q, e⟩ := c
            refine (ih _ (sizeOf_at e) q rfl _ fun _ => shaped_at w' e).2 fun u mu => ?_
            obtain ⟨f, mf, e'⟩ := List.mem_filterMap.mp mu
            exact (k f mf).params i q u e' e
          · refine .same .void fun u mu => ?_
            obtain ⟨f, mf, e'⟩ := List.mem_filterMap.mp mu
            exact absurd (at_some (k f mf).accepts e') c
      · intro h
        obtain ⟨fs, rfl, k⟩ := map_of (f := FuncSig.raw) (P := fun f => SigKeeps H Δ f F) fun t mt =>
          ⟨_, keeps_func_right (G := F) (h t mt)⟩
        have acc : F.Accepts F.req.length := ⟨Nat.le_refl _, .inr (Nat.le_add_right _ _)⟩
        refine .func a F.req.length (fun f mf => ⟨(k f mf).async, (k f mf).accepts _ acc⟩) ?_
          fun i l => ?_
        · refine (ih _ small t rfl _ wt).2 fun u mu => ?_
          obtain ⟨f, mf, rfl⟩ := List.mem_map.mp mu
          exact (k f mf).ret
        · obtain ⟨q, e⟩ := Option.isSome_iff_exists.mp ((F.at_isSome_iff i).mpr ⟨_, l, acc⟩)
          refine (ih _ (sizeOf_at e) q rfl _ fun _ => shaped_at w' e).1 fun u mu => ?_
          obtain ⟨f, mf, e'⟩ := List.mem_filterMap.mp mu
          exact (k f mf).params i u q e e'
    | param p =>
      refine ⟨fun h => .same (.param p) fun t mt => ?_, fun h => .same (.param p) fun t mt => ?_⟩
      · have := h t mt
        cases this with | sub h => exact (h.head.resolve_right o).symm
      · have := h t mt
        cases this with | sub h => exact h.tail.resolve_right o
    | _ => first | exact absurd rfl fx | exact absurd trivial o

/-- One property serves properties of these types, `none` for a readonly one,
as soon as some type `t` does: below what each read gives, and the type of each
that is written. `OneFor.writable` asks for a writable one, whose type `t` then
is; where all are readonly, `OneFor.readonly` finds the bound that `t` shows. -/
theorem OneFor.prop {H : Hier} (wf : Shaped H) {Δ : Env} (hΔ : ShapedEnv H Δ) (ok : BasesOk H Δ)
    {t : Ty} (w : t ≠ .void → ShapedTy H Δ t) {ks : List MemberKind}
    (h : ∀ k ∈ ks, ∃ r w, k = .prop r w ∧ Keeps H Δ t r ∧ ∀ v, w = some v → r = t ∧ v = t) :
    OneFor H Δ ks := by
  by_cases e : ∃ r v, .prop r (some v) ∈ ks
  · exact .writable t e h
  have all : ∃ rs : List Ty, ks = rs.map (.prop · none) ∧ ∀ r ∈ rs, Keeps H Δ t r := by
    induction ks with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons k ks ih =>
      obtain ⟨r, x, rfl, l, _⟩ := h k (.head _)
      obtain ⟨rs, rfl, a⟩ := ih (fun k m => h k (.tail _ m)) fun ⟨r, v, m⟩ => e ⟨r, v, .tail _ m⟩
      cases x with
      | none => exact ⟨r :: rs, rfl, by simpa using ⟨l, a⟩⟩
      | some v => exact absurd ⟨r, v, .head _⟩ e
  obtain ⟨rs, rfl, a⟩ := all
  exact .readonly rs rfl ((bounds_complete wf hΔ ok t rs w).1 a)

end Types
