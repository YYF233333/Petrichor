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

end Types
