import Types.Spec.Conv
import Types.Proof.Order

/-
At most one rule converts a type to another (03:9-23), and lemmas about layers
of `Option`.
-/

namespace Types

theorem options_peel {t : Ty} (h : ∀ u, t ≠ .option u) (n : Nat) : (Ty.options n t).peel = (n, t)
    := by
  induction n with
  | zero => cases t <;> first | rfl | exact absurd rfl (h _)
  | succ n ih => simp [Ty.options, TyN.peel, ih]

theorem Conv.not_keeps {H : Hier} {Δ : Env} {o : Origin} {s t : Ty} {k : ConvKind} (h : Conv H Δ o
    s t k)
    (n : k ≠ .same) (n' : k ≠ .upcast) : ¬ Keeps H Δ s t := by
  have flat {s t : Ty} (a : s ≠ t) (b : ¬ IsObject Δ s) (c : ∀ t, ¬ (Keeps H Δ s t ∧ ¬ Sub H Δ s
      t)) : ¬ Keeps H Δ s t := by
    intro k
    by_cases e : Sub H Δ s t
    · exact a (e.head.resolve_right b)
    · exact c t ⟨k, e⟩
  cases h with
  | same => exact absurd rfl n
  | upcast => exact absurd rfl n'
  | option _ _ _ _ _ k _ => exact k
  | result k => exact k
  | settled k => exact k
  | widen w =>
    intro k
    cases k with
    | sub k => cases w <;> (have := k.head.resolve_right (by simp [IsObject]); cases this)
    | _ => cases w
  | toVariant a _ =>
    intro k
    cases k with
    | sub k =>
      have := k.tail.resolve_right (by simp [IsObject])
      exact a this
  | toArray | toDict | toCallable | toSignal =>
    intro k
    cases k with
    | sub k => have := k.head.resolve_right (by simp [IsObject]); cases this

/-- The rule for values that do not go up unchanged, told by the target. -/
def Ty.ruleTo : Ty → ConvKind
  | .option _ => .option
  | .result _ _ => .result
  | .settled _ => .settled
  | .variant => .toVariant
  | .builtin .bareArray | .builtin .bareDict | .builtin .bareCallable | .builtin .bareSignal =>
      .toBare
  | _ => .widen

theorem Conv.rule {H : Hier} {Δ : Env} {o : Origin} {s t : Ty} {k : ConvKind} (h : Conv H Δ o s t k)
    (n : k ≠ .same) (n' : k ≠ .upcast) : k = t.ruleTo := by
  cases h with
  | same => exact absurd rfl n
  | upcast => exact absurd rfl n'
  | widen w => cases w <;> rfl
  | @option _ _ t _ m _ _ _ l => cases m with | zero => omega | succ m => rfl
  | _ => rfl

/-- At most one rule of 03:9-23 converts one type to another. -/
theorem Conv.unique {H : Hier} {Δ : Env} {o : Origin} {s t : Ty} {k l : ConvKind} (h : Conv H Δ o s
    t k)
    (h' : Conv H Δ o s t l) : k = l := by
  have up {k} (h : Conv H Δ o s t k) (n : k ≠ .same) (c : Keeps H Δ s t) : k = .upcast := by
    by_cases n' : k = .upcast
    · exact n'
    · exact absurd c (h.not_keeps n n')
  have same {k} (h : Conv H Δ o s t k) : k = .same ↔ s = t := by
    constructor
    · rintro rfl; cases h; rfl
    · intro e
      by_cases n : k = .same
      · exact n
      · have := up h n (e ▸ .refl s)
        subst this
        cases h with | upcast _ n => exact absurd e n
  by_cases e : s = t
  · rw [(same h).mpr e, (same h').mpr e]
  · have n := mt (same h).mp e
    have n' := mt (same h').mp e
    by_cases c : Keeps H Δ s t
    · rw [up h n c, up h' n' c]
    · have nu {k} (h : Conv H Δ o s t k) : k ≠ .upcast := by
        rintro rfl
        cases h with | upcast _ _ k => exact c k
      rw [h.rule n (nu h), h'.rule n' (nu h')]

/-! ## Layers of `Option` -/

theorem options_subst (σ : Subst Unit) (n : Nat) (t : Ty) : (Ty.options n t).subst σ = Ty.options n
    (t.subst σ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Ty.options, ih]

theorem options_add (m n : Nat) (t : Ty) : Ty.options m (Ty.options n t) = Ty.options (m + n) t :=
    by
  induction m with
  | zero => simp [Ty.options]
  | succ m ih => rw [Nat.succ_add]; simp [Ty.options, ih]

theorem options_of_peel (t : Ty) : t = Ty.options t.peel.1 t.peel.2 ∧ ∀ u, t.peel.2 ≠ .option u :=
    by
  induction t using TyN.peel.induct with
  | case1 t ih => simp only [TyN.peel, Ty.options]; exact ⟨congrArg _ ih.1, ih.2⟩
  | case2 t h => rw [TyN.peel]; exact ⟨rfl, h⟩; exact h

/-! ## Layers in generic bodies -/

/-- Only a parameter can fail to say whether its values may be `None`. -/
theorem notNil_known {H : Hier} {Δ : Env} {s : Ty} (v : s ≠ .void) (w : s ≠ .variant)
    (o : ∀ u, s ≠ .option u) (p : ∀ p, s ≠ .param p) : Has H Δ .notNil s := by
  cases s <;> first
    | exact absurd rfl v | exact absurd rfl w | exact absurd rfl (o _) | exact absurd rfl (p _)
    | exact has_yes (by simp) rfl

theorem peel_options (n : Nat) (t : Ty) : (Ty.options n t).peel.1 = n + t.peel.1 := by
  induction n with
  | zero => simp [Ty.options]
  | succ n ih => simp only [Ty.options, TyN.peel, ih]; omega

theorem peel_flat {t : Ty} (h : ∀ u, t ≠ .option u) : t.peel.1 = 0 := by
  have := options_peel h 0; rw [Ty.options] at this; rw [this]

theorem subst_options (σ : Subst Unit) (n : Nat) (t : Ty) :
    (Ty.options n t).subst σ = Ty.options n (t.subst σ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Ty.options, subst_option, ih]

/-- An instance puts as many new layers around a value as the generic body: where
a layer is there already, or the target is not a nullable `Variant`. So `f(None)`
of `func f[X](a: X?) -> X??: return a` is `Some(None)` for every `X`. Without a
layer, `X ⇒ Variant?` goes by the type that `X` stands for (03:21). -/
theorem Conv.new_layers {H : Hier} {Δ Δ' : Env} {σ : Subst Unit} {o : Origin} {s t : Ty}
    (wf : Shaped H) (hσ : Meets H Δ Δ' σ) (w : ShapedTy H Δ s) (h : Conv H Δ o s t .option)
    (c : s.peel.1 ≠ 0 ∨ t.peel.2 ≠ .variant) :
    ∃ d, t.peel.1 = s.peel.1 + d ∧ (t.subst σ).peel.1 = (s.subst σ).peel.1 + d := by
  generalize e : ConvKind.option = k at h
  cases h with
  | @option _ s t n m k hs ht _ le room _ c' =>
    rw [options_peel hs, options_peel ht] at c
    refine ⟨m - n, by rw [options_peel hs, options_peel ht]; simp only; omega, ?_⟩
    rw [subst_options, subst_options, peel_options, peel_options]
    suffices (s.subst σ).peel.1 = (t.subst σ).peel.1 by omega
    have ws : ShapedTy H Δ s := by
      clear c hs ht room c' le
      rename_i k; clear k
      induction n with
      | zero => exact w
      | succ n ih => cases w with | option w => exact ih w
    have flat {u : Ty} (n : ∀ v, u.subst σ ≠ .option v) : (u.subst σ).peel.1 = 0 := peel_flat n
    -- A type that is known keeps its outermost form.
    have known {u : Ty} (p : ∀ p, u ≠ .param p) (o : ∀ v, u ≠ .option v) : (u.subst σ).peel.1 = 0 := by
      refine flat fun v => ?_
      cases u <;> first
        | exact absurd rfl (p _) | exact absurd rfl (o _) | (simp; done)
        | (rw [subst_func]; cases ‹Option Ty› <;> simp [Ty.mkFunc])
    have object {u : Ty} (h : IsObject Δ u) (o : ∀ v, u ≠ .option v) : (u.subst σ).peel.1 = 0 := by
      by_cases x : ∃ p, u = .param p
      · obtain ⟨p, rfl⟩ := x
        obtain ⟨b, e, n⟩ := h
        obtain ⟨u, m⟩ := List.exists_mem_of_ne_nil _ n
        have := ((hσ _ _ e).1 u m).object_of (by cases u <;> simp [Upper.ty, ClassApp.ty, IfaceApp.ty, IsObject])
        exact flat fun v e => by rw [subst_param] at e; rw [e] at this; exact this
      · exact known (fun p e => x ⟨p, e⟩) o
    by_cases st : s = t
    · rw [st]
    cases c' with
    | same => exact absurd rfl st
    | upcast _ _ k =>
      cases k with
      | sub k => rw [object (k.head.resolve_left st) hs, object (k.tail.resolve_left st) ht]
      | option => exact absurd rfl (hs _)
      | _ => rw [known (by simp) hs, known (by simp) ht]
    | widen w => cases w <;> rw [known (by simp) hs, known (by simp) ht]
    | @option _ _ _ _ m' _ _ _ m1 =>
      cases m' with
      | zero => omega
      | succ m' => exact absurd rfl (ht (Ty.options m' _))
    | toVariant v _ =>
      have n := (room rfl v).resolve_right fun z => by
        rcases c with c | c
        · exact c z
        · exact c rfl
      rw [known (by simp) ht]
      exact flat fun v e => not_has_no (t := .option v) rfl (e ▸ n.subst wf hσ ws)
    | _ => rw [known (by simp) hs, known (by simp) ht]
  | _ => cases e

end Types
