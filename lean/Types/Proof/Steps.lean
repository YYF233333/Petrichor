module

public import Types.Proof.Order
import all Types.Normal
import all Types.Spec.Meet

public section

/-
Going up keeps the shape, and the bases of one type form one line.
-/

namespace Types

/-! ## Going up keeps the shape -/

theorem Up.shaped {H : Hier} (wf : Shaped H) {Δ : Env} (hΔ : ShapedEnv H Δ) {s t : Ty}
    (h : Up H Δ s t) (w : ShapedTy H Δ s) : ShapedTy H Δ t := by
  have named (n : NameId) (h : (H.cls? (.engine n)).isSome = true) :
      ShapedTy H Δ (.cls (.engine n) []) := by
    obtain ⟨e, h⟩ := Option.isSome_iff_exists.mp h
    exact .cls h (by simp [((wf.classes _ _ h).engine n rfl).1]) (by simp)
  cases h with
  | base e l b =>
    cases w with
    | cls _ _ ws => exact ((wf.classes _ _ e).base _ b).1.subst (of_shaped l ws)
  | implements e l i =>
    cases w with
    | cls _ _ ws => exact ((wf.classes _ _ e).ifaces _ i).1.subst (of_shaped l ws)
  | parent e l j =>
    cases w with
    | iface _ _ ws => exact ((wf.ifaces _ _ e).parents _ j).1.subst (of_shaped l ws)
  | object => exact named _ wf.object
  | bareScene t =>
    refine named _ ?_
    rcases wf.scene.first with e | ⟨_, l, _⟩ | ⟨_, _, e, _⟩
    · simp only [Hier.scene, TyN.cls.injEq, ClassRef.engine.injEq, and_true] at e
      rw [e]
      rcases wf.resource.first with e | ⟨_, l, _⟩ | ⟨_, _, e, _⟩
      · simp only [TyN.cls.injEq, ClassRef.engine.injEq, and_true] at e
        rw [e]
        rcases wf.refCounted.first with e | ⟨_, l, _⟩ | ⟨_, _, e, _⟩
        · simp only [Hier.object, TyN.cls.injEq, ClassRef.engine.injEq, and_true] at e
          rw [e]; exact wf.object
        · cases l <;> simp_all
        · cases e
      · cases l <;> simp_all
      · cases e
    · cases l <;> simp_all
    · cases e
  | param e m => exact hΔ.uppers _ (bound_mem e) _ m

theorem Sub.shaped {H : Hier} (wf : Shaped H) {Δ : Env} (hΔ : ShapedEnv H Δ) {s t : Ty}
    (h : Sub H Δ s t) : ShapedTy H Δ s → ShapedTy H Δ t := by
  induction h with
  | refl => exact id
  | trans _ _ h₁ h₂ => exact h₂ ∘ h₁
  | base e l b => exact (Up.base e l b).shaped wf hΔ
  | implements e l i => exact (Up.implements e l i).shaped wf hΔ
  | parent e l j => exact (Up.parent e l j).shaped wf hΔ
  | object e l => exact (Up.object e l).shaped wf hΔ
  | scene _ ih => intro w; cases w with | packedScene w => exact .packedScene (ih w)
  | bareScene t => exact (Up.bareScene t).shaped wf hΔ
  | param e m => exact (Up.param e m).shaped wf hΔ

/-! ## Every class is below `Object`, and its bases form one line -/

theorem Lower.wf (H : Hier) : WellFounded H.Lower := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) fun t : Ty => (Ty.wraps t, H.height t))
    ?_ (InvImage.wf _ (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ ⟨_, Nat.lt_wfRel.wf⟩).wf)
  intro s t h
  simp only [InvImage, Prod.lex_def]
  exact h

theorem cls_below_object {H : Hier} (wf : Shaped H) {Δ : Env} (hΔ : ShapedEnv H Δ) :
    ∀ s : Ty, ShapedTy H Δ s → (∃ c as, s = .cls c as) → Sub H Δ s H.object := by
  intro s
  induction s using (Lower.wf H).induction with
  | _ s ih =>
    rintro w ⟨c, as, rfl⟩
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
        exact .refl _
      | some b =>
        have up : Up H Δ (.cls c as) _ := .base hc l hb
        exact up.sub.trans (ih _ (up.lower wf) (up.shaped wf hΔ (.cls hc l ws))
          ⟨b.cls, _, by simp [ClassApp.ty]; rfl⟩)

theorem object_top {H : Hier} (wf : Shaped H) {Δ : Env} {t : Ty} (h : Sub H Δ H.object t) :
    t = H.object := by
  rcases h.first with e | ⟨_, u, _⟩ | ⟨_, _, e, _⟩
  · exact e.symm
  · unfold Hier.object at u
    cases u with
    | base e _ b => rw [(wf.classes _ _ e).root.mpr rfl] at b; cases b
    | implements e _ i => rw [((wf.classes _ _ e).engine _ rfl).2.1] at i; cases i
  · cases e

theorem subst_iface_app (σ : Subst Unit) (i : IfaceApp) :
    i.ty.subst σ = .iface i.iface (i.args.map (Ty.subst σ)) := by simp [IfaceApp.ty]

theorem subst_class_app (σ : Subst Unit) (b : ClassApp) :
    b.ty.subst σ = .cls b.cls (b.args.map (Ty.subst σ)) := by simp [ClassApp.ty]

/-- The only class above an interface is `Object`. -/
theorem above_iface {H : Hier} (wf : Shaped H) {Δ : Env} :
    ∀ s : Ty, (∃ i as, s = .iface i as) → ∀ {c as}, Sub H Δ s (.cls c as) → .cls c as = H.object := by
  intro s
  induction s using (Lower.wf H).induction with
  | _ s ih =>
    rintro ⟨i, as, rfl⟩ c bs h
    rcases h.first with e | ⟨t, u, k⟩ | ⟨_, _, e, _⟩
    · cases e
    · have l := u.lower wf
      cases u with
      | parent e _ j => exact ih _ l ⟨_, _, subst_iface_app _ _⟩ k
      | object => exact object_top wf k
    · cases e

/-- The constraints of a parameter can hold of one object together, as far as
bases go. -/
@[expose] def BasesOk (H : Hier) (Δ : Env) : Prop :=
  ∀ p b, Δ.bound? p = some b → ∀ u ∈ b.uppers, ∀ v ∈ b.uppers, BasesMeet H Δ u.ty v.ty

theorem BasesMeet.up {H : Hier} {Δ : Env} {s s' t t' : Ty} (h : BasesMeet H Δ s t)
    (hs : Sub H Δ s s') (ht : Sub H Δ t t') : BasesMeet H Δ s' t' :=
  ⟨fun _ _ _ _ a b => h.1 _ _ _ _ (hs.trans a) (ht.trans b),
    fun _ _ _ _ a b => h.2 _ _ _ _ (hs.trans a) (ht.trans b)⟩

/-- All classes above a type that is not a parameter lie on one line. -/
theorem on_line {H : Hier} (wf : Shaped H) {Δ : Env} (hΔ : ShapedEnv H Δ) :
    ∀ s : Ty, ShapedTy H Δ s → (∀ p, s ≠ .param p) → ∀ {c as d bs}, Sub H Δ s (.cls c as) →
      Sub H Δ s (.cls d bs) → OnOneChain H Δ (.cls c as) (.cls d bs) := by
  intro s
  induction s using (Lower.wf H).induction with
  | _ s ih =>
    intro w np c as d bs h h'
    have obj {c as} (h : Sub H Δ s (.cls c as)) : Sub H Δ (.cls c as) H.object :=
      cls_below_object wf hΔ _ (h.shaped wf hΔ w) ⟨_, _, rfl⟩
    rcases h.first with rfl | ⟨t, u, k⟩ | ⟨_, _, _, e, _⟩
    · exact .inl h'
    · rcases h'.first with rfl | ⟨t', u', k'⟩ | ⟨_, _, _, e, _⟩
      · exact .inr h
      · have l := u.lower wf
        have sh := u.shaped wf hΔ w
        have iface {i : DeclId} {xs : List Ty} (e : t = .iface i xs) :
            OnOneChain H Δ (.cls c as) (.cls d bs) := by
          have := above_iface wf _ ⟨_, _, e⟩ k
          rw [this]; exact .inr (obj h')
        have iface' {i : DeclId} {xs : List Ty} (e : t' = .iface i xs) :
            OnOneChain H Δ (.cls c as) (.cls d bs) := by
          have := above_iface wf _ ⟨_, _, e⟩ k'
          rw [this]; exact .inl (obj h)
        cases u with
        | base e _ b =>
          cases u' with
          | base e' _ b' =>
            cases e.symm.trans e'
            cases b.symm.trans b'
            exact ih _ l sh (by rw [subst_class_app]; simp) k k'
          | implements => exact iface' (subst_iface_app _ _)
        | implements => exact iface (subst_iface_app _ _)
        | parent => exact iface (subst_iface_app _ _)
        | object => rw [object_top wf k]; exact .inr (obj h')
        | bareScene => cases u' with | bareScene => exact ih _ l sh (by simp [Hier.scene]) k k'
        | param => exact absurd rfl (np _)
      · cases e
    · cases e

theorem bases_line {H : Hier} (wf : Shaped H) {Δ : Env} (hΔ : ShapedEnv H Δ) (ok : BasesOk H Δ)
    {s : Ty} (w : ShapedTy H Δ s) : BasesMeet H Δ s s := by
  by_cases c : ∃ p, s = .param p
  · obtain ⟨p, rfl⟩ := c
    have go {c d : ClassRef} {as bs : List Ty} (h : Sub H Δ (.param p) (.cls c as))
        (h' : Sub H Δ (.param p) (.cls d bs)) : ∃ u v : Ty, BasesMeet H Δ u v ∧
          Sub H Δ u (.cls c as) ∧ Sub H Δ v (.cls d bs) := by
      rcases h.first with e | ⟨t, u, k⟩ | ⟨_, _, e, _⟩ <;> try cases e
      rcases h'.first with e | ⟨t', u', k'⟩ | ⟨_, _, e, _⟩ <;> try cases e
      cases u with
      | param e m =>
        cases u' with
        | param e' m' =>
          cases e.symm.trans e'
          exact ⟨_, _, ok _ _ e _ m _ m', k, k'⟩
    refine ⟨fun m as n bs h h' => ?_, fun m as n bs h h' => ?_⟩ <;>
      obtain ⟨u, v, b, k, k'⟩ := go h h'
    · exact b.1 _ _ _ _ k k'
    · exact b.2 _ _ _ _ k k'
  · have np : ∀ p, s ≠ .param p := fun p e => c ⟨p, e⟩
    exact ⟨fun _ _ _ _ h h' => on_line wf hΔ s w np h h',
      fun _ _ _ _ h h' => on_line wf hΔ s w np h h'⟩

/-! ## Constraints that hold give bases that meet -/

/-- One type below the other never fails for the bases. -/
theorem BasesMeet.of_sub {H : Hier} (wf : Shaped H) {Δ : Env} (hΔ : ShapedEnv H Δ)
    (ok : BasesOk H Δ) {s t : Ty} (w : ShapedTy H Δ t) (h : Sub H Δ t s) : BasesMeet H Δ s t :=
  (bases_line wf hΔ ok w).up h (.refl t)

end Types
