module

public import Types.Proof.Subst
import all Types.Normal
import all Types.Spec.Sub
import all Types.Spec.Meet

public section

/-
`≤` and `⊑` are partial orders on types with a legal shape: two types that are
below each other are the same. Every "the least type above these" in the
rules is unique for this reason.
-/

namespace Types

/-! ## A step up lowers a rank -/

/-- How far the declaration of `t` can still go up. `Object` is lowest. -/
@[expose] def Hier.height (H : Hier) : Ty → Nat
  | .cls c _ => if c = .engine H.objectId then 0 else (H.cls? c).elim 0 (·.depth) + 1
  | .iface i _ => (H.iface? i).elim 0 (·.depth) + 1
  | .packedScene t => H.height t
  | .option t => H.height t
  | _ => 0

/-- Scenes around `t`, and one for a type parameter. -/
@[expose] def Ty.wraps : Ty → Nat
  | .packedScene t => Ty.wraps t + 1
  | .option t => Ty.wraps t
  | .param _ => 1
  | _ => 0

/-- `t` ranks below `s`. -/
@[expose] def Hier.Lower (H : Hier) (t s : Ty) : Prop :=
  Ty.wraps t < Ty.wraps s ∨ Ty.wraps t = Ty.wraps s ∧ H.height t < H.height s

theorem Hier.Lower.trans {H : Hier} {s t u : Ty} (h : H.Lower t s) (h' : H.Lower u t) :
    H.Lower u s := by unfold Hier.Lower at *; omega

theorem Hier.Lower.irrefl {H : Hier} {s : Ty} : ¬ H.Lower s s := by
  unfold Hier.Lower; omega

/-- One step up, as the declarations write it. -/
inductive Up (H : Hier) (Δ : Env) : Ty → Ty → Prop where
  | base {c : ClassRef} {e : ClassEntry} {args : List Ty} {b : ClassApp} :
      H.cls? c = some e → args.length = e.typeParams.length → e.base = some b →
      Up H Δ (.cls c args) (b.ty.subst (.of e.typeParams args))
  | implements {c : ClassRef} {e : ClassEntry} {args : List Ty} {i : IfaceApp} :
      H.cls? c = some e → args.length = e.typeParams.length → i ∈ e.implements →
      Up H Δ (.cls c args) (i.ty.subst (.of e.typeParams args))
  | parent {i : DeclId} {e : IfaceEntry} {args : List Ty} {j : IfaceApp} :
      H.iface? i = some e → args.length = e.typeParams.length → j ∈ e.parents →
      Up H Δ (.iface i args) (j.ty.subst (.of e.typeParams args))
  | object {i : DeclId} {e : IfaceEntry} {args : List Ty} :
      H.iface? i = some e → args.length = e.typeParams.length → Up H Δ (.iface i args) H.object
  | bareScene (t : Ty) : Up H Δ (.packedScene t) H.scene
  | param {p : TypeParamId} {b : Bound} {u : Upper} :
      Δ.bound? p = some b → u ∈ b.uppers → Up H Δ (.param p) u.ty

theorem Up.sub {H : Hier} {Δ : Env} {s t : Ty} (h : Up H Δ s t) : Sub H Δ s t := by
  cases h with
  | base e l b => exact .base e l b
  | implements e l i => exact .implements e l i
  | parent e l j => exact .parent e l j
  | object e l => exact .object e l
  | bareScene t => exact .bareScene t
  | param e m => exact .param e m

/-- A path up starts with one step, or stays inside scenes. -/
theorem Sub.first {H : Hier} {Δ : Env} {s u : Ty} (h : Sub H Δ s u) :
    s = u ∨ (∃ t, Up H Δ s t ∧ Sub H Δ t u) ∨
      ∃ a b, s = .packedScene a ∧ u = .packedScene b ∧ Sub H Δ a b := by
  induction h with
  | refl => exact .inl rfl
  | trans h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨t, l, k⟩ | ⟨a, b, rfl, rfl, k⟩
    · exact ih₂
    · exact .inr (.inl ⟨t, l, k.trans h₂⟩)
    · rcases ih₂ with rfl | ⟨t, l, k'⟩ | ⟨b', c, e, rfl, k'⟩
      · exact .inr (.inr ⟨a, b, rfl, rfl, k⟩)
      · cases l
        exact .inr (.inl ⟨_, .bareScene a, k'⟩)
      · cases e
        exact .inr (.inr ⟨a, c, rfl, rfl, k.trans k'⟩)
  | base e l b => exact .inr (.inl ⟨_, .base e l b, .refl _⟩)
  | implements e l i => exact .inr (.inl ⟨_, .implements e l i, .refl _⟩)
  | parent e l j => exact .inr (.inl ⟨_, .parent e l j, .refl _⟩)
  | object e l => exact .inr (.inl ⟨_, .object e l, .refl _⟩)
  | scene h _ => exact .inr (.inr ⟨_, _, rfl, rfl, h⟩)
  | bareScene t => exact .inr (.inl ⟨_, .bareScene t, .refl _⟩)
  | param e m => exact .inr (.inl ⟨_, .param e m, .refl _⟩)

theorem Up.lower {H : Hier} (wf : Shaped H) {Δ : Env} {s t : Ty} (h : Up H Δ s t) :
    H.Lower t s := by
  cases h with
  | @base c e args b hc _ hb =>
    have w := wf.classes _ _ hc
    obtain ⟨_, d, hd, l⟩ := w.base _ hb
    have n : c ≠ .engine H.objectId := fun h => by rw [w.root.mpr h] at hb; cases hb
    refine .inr ⟨?_, ?_⟩
    · simp [ClassApp.ty, Ty.wraps]
    · simp only [ClassApp.ty, subst_cls, Hier.height, n, hc, hd, ↓reduceIte, Option.elim]
      split <;> omega
  | @implements c e args i hc _ hi =>
    have w := wf.classes _ _ hc
    obtain ⟨_, d, hd, l⟩ := w.ifaces _ hi
    have n : c ≠ .engine H.objectId := fun h => by
      have := (w.engine _ h).2.1; rw [this] at hi; cases hi
    refine .inr ⟨by simp [IfaceApp.ty, Ty.wraps], ?_⟩
    simp only [IfaceApp.ty, subst_iface, Hier.height, n, hc, hd, ↓reduceIte, Option.elim]
    omega
  | @parent i e args j hi _ hj =>
    obtain ⟨_, d, hd, l⟩ := (wf.ifaces _ _ hi).parents _ hj
    refine .inr ⟨by simp [IfaceApp.ty, Ty.wraps], ?_⟩
    simp only [IfaceApp.ty, subst_iface, Hier.height, hi, hd, Option.elim]
    omega
  | object hi _ => exact .inr ⟨by simp [Hier.object, Ty.wraps], by simp [Hier.object, Hier.height]⟩
  | bareScene t => exact .inl (by simp [Hier.scene, Ty.wraps])
  | @param p b u _ _ => exact .inl (by cases u <;> simp [Upper.ty, ClassApp.ty, IfaceApp.ty, Ty.wraps])

theorem Sub.lower {H : Hier} (wf : Shaped H) {Δ : Env} {s t : Ty} (h : Sub H Δ s t) :
    s = t ∨ H.Lower t s := by
  induction h with
  | refl => exact .inl rfl
  | trans _ _ h₁ h₂ =>
    rcases h₁ with rfl | h₁
    · exact h₂
    · rcases h₂ with rfl | h₂
      · exact .inr h₁
      · exact .inr (h₁.trans h₂)
  | base e l b => exact .inr ((Up.base (Δ := Δ) e l b).lower wf)
  | implements e l i => exact .inr ((Up.implements (Δ := Δ) e l i).lower wf)
  | parent e l j => exact .inr ((Up.parent (Δ := Δ) e l j).lower wf)
  | object e l => exact .inr ((Up.object (Δ := Δ) e l).lower wf)
  | scene _ ih =>
    rcases ih with rfl | ih
    · exact .inl rfl
    · refine .inr ?_
      unfold Hier.Lower at ih ⊢
      simp only [Ty.wraps, Hier.height]
      omega
  | bareScene t => exact .inr ((Up.bareScene (Δ := Δ) t).lower wf)
  | param e m => exact .inr ((Up.param e m).lower wf)

theorem Sub.antisymm {H : Hier} (wf : Shaped H) {Δ : Env} {s t : Ty} (h : Sub H Δ s t)
    (h' : Sub H Δ t s) : s = t := by
  rcases h.lower wf with e | l
  · exact e
  · rcases h'.lower wf with e | l'
    · exact e.symm
    · exact absurd (l.trans l') Hier.Lower.irrefl

/-! ## Functions with the same calls and the same positions -/

theorem FuncSig.at_lt (s : FuncSig) (i : Nat) (h : i < s.req.length + s.opt.length) :
    s.at i = (s.req ++ s.opt)[i]? := by
  have : i < (s.req ++ s.opt).length := by simpa using h
  simp [FuncSig.at, List.getElem?_eq_getElem this]

theorem FuncSig.at_ge (s : FuncSig) (i : Nat) (h : s.req.length + s.opt.length ≤ i) :
    s.at i = s.rest := by
  have : (s.req ++ s.opt)[i]? = none := List.getElem?_eq_none (by simpa using h)
  simp [FuncSig.at, this]

theorem FuncSig.at_isSome (s : FuncSig) (i : Nat) :
    (s.at i).isSome = true ↔ s.rest.isSome = true ∨ i < s.req.length + s.opt.length := by
  by_cases h : i < s.req.length + s.opt.length
  · rw [s.at_lt i h, List.getElem?_eq_getElem (by simpa using h)]; simp [h]
  · rw [s.at_ge i (Nat.le_of_not_lt h)]; simp [h]

/-- There is an argument at position `i` exactly when some call has more
than `i` arguments. -/
theorem FuncSig.at_isSome_iff (s : FuncSig) (i : Nat) :
    (s.at i).isSome = true ↔ ∃ n, i < n ∧ s.Accepts n := by
  rw [s.at_isSome]
  constructor
  · rintro (h | h)
    · exact ⟨s.req.length + i + 1, by omega, by omega, .inl h⟩
    · exact ⟨_, h, Nat.le_add_right _ _, .inr (Nat.le_refl _)⟩
  · rintro ⟨n, l, _, h | h⟩
    · exact .inl h
    · exact .inr (Nat.lt_of_lt_of_le l h)

/-- Two normal signatures that accept the same calls and have the same type at
every position are the same (02:187). -/
theorem sig_ext {ps qs ps' qs' : List Ty} {r r' : Option Ty} {a : Bool} {t : Ty}
    (n : r.isSome = true → qs.getLast? ≠ r) (n' : r'.isSome = true → qs'.getLast? ≠ r')
    (acc : ∀ k, (FuncSig.mk a ps qs r t).Accepts k ↔ (FuncSig.mk a ps' qs' r' t).Accepts k)
    (pos : ∀ i, (FuncSig.mk a ps qs r t).at i = (FuncSig.mk a ps' qs' r' t).at i) :
    ps = ps' ∧ qs = qs' ∧ r = r' := by
  have lreq : ps.length = ps'.length := by
    have h₁ := (acc ps.length).mp ⟨Nat.le_refl _, .inr (by simp)⟩
    have h₂ := (acc ps'.length).mpr ⟨Nat.le_refl _, .inr (by simp)⟩
    exact Nat.le_antisymm h₂.1 h₁.1
  have hr : r = r' := by
    have h := pos (ps.length + qs.length + (ps'.length + qs'.length))
    rwa [FuncSig.at_ge _ _ (by simp), FuncSig.at_ge _ _ (by simp)] at h
  subst hr
  have key {xs ys : List Ty} (nx : r.isSome = true → ys.getLast? ≠ r)
      (p : ∀ i, (FuncSig.mk a ps xs r t).at i = (FuncSig.mk a ps' ys r t).at i) :
      ys.length ≤ xs.length := by
    refine Nat.le_of_not_lt fun l => ?_
    have h := p (ps'.length + (ys.length - 1))
    rw [FuncSig.at_ge _ _ (by simp only; omega), FuncSig.at_lt _ _ (by simp only; omega)] at h
    simp only [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h
    rw [← List.getLast?_eq_getElem?] at h
    refine nx ?_ h.symm
    rw [h, List.getLast?_isSome]
    intro e; simp [e] at l
  have lopt : qs.length = qs'.length := by
    refine Nat.le_antisymm ?_ (key n' pos)
    refine Nat.le_of_not_lt fun l => ?_
    have h := pos (ps.length + (qs.length - 1))
    rw [FuncSig.at_lt _ _ (by simp only; omega), FuncSig.at_ge _ _ (by simp only; omega)] at h
    simp only [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h
    rw [← List.getLast?_eq_getElem?] at h
    refine n ?_ h
    rw [← h, List.getLast?_isSome]
    intro e; simp [e] at l
  have all : ps ++ qs = ps' ++ qs' := by
    refine List.ext_getElem? fun i => ?_
    by_cases l : i < ps.length + qs.length
    · have h := pos i
      rwa [FuncSig.at_lt _ _ l, FuncSig.at_lt _ _ (by simp only; omega)] at h
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  obtain ⟨h₁, h₂⟩ := List.append_inj all lreq
  exact ⟨h₁, h₂, rfl⟩

/-! ## The upcast -/

theorem Sub.head {H : Hier} {Δ : Env} {s t : Ty} (h : Sub H Δ s t) : s = t ∨ IsObject Δ s := by
  induction h with
  | refl => exact .inl rfl
  | trans _ _ h₁ h₂ =>
    rcases h₁ with rfl | h₁
    · exact h₂
    · exact .inr h₁
  | param e m => exact .inr ⟨_, e, List.ne_nil_of_mem m⟩
  | _ => exact .inr trivial

/-- Below an object there are only objects, by the nominal order. -/
theorem Keeps.sub_of_object {H : Hier} {Δ : Env} {s t : Ty} (h : Keeps H Δ s t)
    (o : IsObject Δ t) : Sub H Δ s t := by
  cases h with
  | sub h => exact h
  | _ => exact o.elim

theorem Keeps.antisymm {H : Hier} (wf : Shaped H) {Δ : Env} {s t : Ty} (h : Keeps H Δ s t) :
    ShapedTy H Δ s → ShapedTy H Δ t → Keeps H Δ t s → s = t := by
  have flat {s t : Ty} (h : Sub H Δ s t) (o : ¬ IsObject Δ s) : s = t := h.head.resolve_right o
  have void_or {s t : Ty} (h : Keeps H Δ s t) (h' : Keeps H Δ t s)
      (ih : ShapedTy H Δ s → ShapedTy H Δ t → Keeps H Δ t s → s = t)
      (w : s ≠ .void → ShapedTy H Δ s) (w' : t ≠ .void → ShapedTy H Δ t) : s = t := by
    have v {s t : Ty} (h : Keeps H Δ s t) (e : s = .void) : t = .void := by
      subst e
      cases h with
      | sub h => exact (flat h id).symm
    by_cases e : s = .void
    · rw [e, v h e]
    · exact ih (w e) (w' fun e' => e (v h' e')) h'
  induction h with
  | sub h =>
    intro _ _ h'
    rcases h.head with e | o
    · exact e
    · exact h.antisymm wf (h'.sub_of_object o)
  | option _ ih =>
    intro w w' h'
    cases w with | option w => cases w' with | option w' =>
    cases h' with
    | sub h => exact (flat h id).symm
    | option h => rw [ih w w' h]
  | result _ _ ih₁ ih₂ =>
    intro w w' h'
    cases w with | result w₁ w₂ => cases w' with | result w₁' w₂' =>
    cases h' with
    | sub h => exact (flat h id).symm
    | result h₁ h₂ => rw [ih₁ w₁ w₁' h₁, ih₂ w₂ w₂' h₂]
  | task h ih =>
    intro w w' h'
    cases w with | task w => cases w' with | task w' =>
    cases h' with
    | sub h => exact (flat h id).symm
    | task h' => rw [void_or h h' ih w w']
  | settled h ih =>
    intro w w' h'
    cases w with | settled w => cases w' with | settled w' =>
    cases h' with
    | sub h => exact (flat h id).symm
    | settled h' => rw [void_or h h' ih w w']
  | @func a ps qs ps' qs' r r' t t' acc hp ht ihp iht =>
    intro w w' h'
    cases w with | func w₁ w₂ w₃ w₄ n => cases w' with | func w₁' w₂' w₃' w₄' n' =>
    cases h' with
    | sub h => exact (flat h id).symm
    | func acc' hp' ht' =>
      have mem {ps qs : List Ty} {r : Option Ty} {t p : Ty} {i : Nat}
          (h₁ : ∀ p ∈ ps, ShapedTy H Δ p) (h₂ : ∀ p ∈ qs, ShapedTy H Δ p)
          (h₃ : ∀ u, r = some u → ShapedTy H Δ u)
          (e : (FuncSig.mk a ps qs r t).at i = some p) : ShapedTy H Δ p := by
        simp only [FuncSig.at] at e
        split at e
        · rename_i u eu
          cases e
          rcases List.mem_append.mp (List.mem_of_getElem? eu) with m | m
          · exact h₁ _ m
          · exact h₂ _ m
        · exact h₃ _ e
      have acc₂ k : (FuncSig.mk a ps qs r t).Accepts k ↔ (FuncSig.mk a ps' qs' r' t').Accepts k :=
        ⟨acc' k, acc k⟩
      have some_iff i :
          ((FuncSig.mk a ps qs r t).at i).isSome = ((FuncSig.mk a ps' qs' r' t').at i).isSome := by
        rw [Bool.eq_iff_iff, FuncSig.at_isSome_iff, FuncSig.at_isSome_iff]
        exact exists_congr fun k => and_congr_right fun _ => acc₂ k
      have pos i : (FuncSig.mk a ps qs r t).at i = (FuncSig.mk a ps' qs' r' t).at i := by
        have e : (FuncSig.mk a ps' qs' r' t).at i = (FuncSig.mk a ps' qs' r' t').at i := rfl
        rw [e]
        have so := some_iff i
        cases e₁ : (FuncSig.mk a ps qs r t).at i with
        | none => rw [e₁] at so; exact (Option.isNone_iff_eq_none.mp (by simpa using so.symm)).symm
        | some p =>
          rw [e₁] at so
          obtain ⟨p', e₂⟩ := Option.isSome_iff_exists.mp so.symm
          rw [e₂, ihp i p p' e₂ e₁ (mem w₁' w₂' w₃' e₂) (mem w₁ w₂ w₃ e₁) (hp' i p' p e₁ e₂)]
      obtain ⟨rfl, rfl, rfl⟩ := sig_ext n n' acc₂ pos
      rw [void_or ht ht' iht w₄ w₄']

theorem Keeps.refl {H : Hier} {Δ : Env} (t : Ty) : Keeps H Δ t t := .sub (.refl t)

/-- What `F` accepts and `G` accepts more, it has a position for. -/
theorem at_some {F G : FuncSig} (acc : ∀ n, G.Accepts n → F.Accepts n) {i : Nat} {p : Ty}
    (h : G.at i = some p) : ∃ q, F.at i = some q := by
  have := (G.at_isSome_iff i).mp (by rw [h]; rfl)
  obtain ⟨n, l, a⟩ := this
  exact Option.isSome_iff_exists.mp ((F.at_isSome_iff i).mpr ⟨n, l, acc n a⟩)

theorem Sub.tail {H : Hier} {Δ : Env} {s t : Ty} (h : Sub H Δ s t) : s = t ∨ IsObject Δ t := by
  induction h with
  | refl => exact .inl rfl
  | trans _ _ h₁ h₂ =>
    rcases h₂ with rfl | h₂
    · exact h₁
    · exact .inr h₂
  | param _ _ => rename_i u _ _; cases u <;> exact .inr trivial
  | _ => exact .inr (by first | trivial | (simp [ClassApp.ty, IfaceApp.ty, IsObject]))

theorem Keeps.sub_of_object' {H : Hier} {Δ : Env} {s t : Ty} (h : Keeps H Δ s t)
    (o : IsObject Δ s) : Sub H Δ s t := by
  cases h with
  | sub h => exact h
  | _ => exact o.elim

/-- Parameters turn the order round, so both sides are proved at once. -/
theorem Keeps.trans_both {H : Hier} {Δ : Env} {s t : Ty} (h : Keeps H Δ s t) :
    (∀ u, Keeps H Δ t u → Keeps H Δ s u) ∧ (∀ r, Keeps H Δ r s → Keeps H Δ r t) := by
  have flat {s t : Ty} (h : Sub H Δ s t) (o : ¬ IsObject Δ s) : s = t := h.head.resolve_right o
  have flat' {s t : Ty} (h : Sub H Δ s t) (o : ¬ IsObject Δ t) : s = t := h.tail.resolve_right o
  induction h with
  | sub h =>
    refine ⟨fun u h' => ?_, fun r h' => ?_⟩
    · rcases h.tail with rfl | o
      · exact h'
      · exact .sub (h.trans (h'.sub_of_object' o))
    · rcases h.head with rfl | o
      · exact h'
      · exact .sub ((h'.sub_of_object o).trans h)
  | option h ih =>
    refine ⟨fun u h' => ?_, fun r h' => ?_⟩ <;> cases h' with
    | sub h' => first | rw [← flat h' id]; exact .option h | rw [flat' h' id]; exact .option h
    | option h' => exact .option (by first | exact ih.1 _ h' | exact ih.2 _ h')
  | task h ih =>
    refine ⟨fun u h' => ?_, fun r h' => ?_⟩ <;> cases h' with
    | sub h' => first | rw [← flat h' id]; exact .task h | rw [flat' h' id]; exact .task h
    | task h' => exact .task (by first | exact ih.1 _ h' | exact ih.2 _ h')
  | settled h ih =>
    refine ⟨fun u h' => ?_, fun r h' => ?_⟩ <;> cases h' with
    | sub h' => first | rw [← flat h' id]; exact .settled h | rw [flat' h' id]; exact .settled h
    | settled h' => exact .settled (by first | exact ih.1 _ h' | exact ih.2 _ h')
  | result h₁ h₂ ih₁ ih₂ =>
    refine ⟨fun u h' => ?_, fun r h' => ?_⟩ <;> cases h' with
    | sub h' => first | rw [← flat h' id]; exact .result h₁ h₂ | rw [flat' h' id]; exact .result h₁ h₂
    | result h₁' h₂' =>
      first
      | exact .result (ih₁.1 _ h₁') (ih₂.1 _ h₂')
      | exact .result (ih₁.2 _ h₁') (ih₂.2 _ h₂')
  | func acc hp ht ihp iht =>
    refine ⟨fun u h' => ?_, fun r h' => ?_⟩ <;> cases h' with
    | sub h' => first | rw [← flat h' id]; exact .func acc hp ht | rw [flat' h' id]; exact .func acc hp ht
    | func acc' hp' ht' =>
      first
      | refine .func (fun n a => acc n (acc' n a)) (fun i p q eq ep => ?_) (iht.1 _ ht')
        obtain ⟨m, em⟩ := at_some acc' eq
        exact (ihp i p m em ep).2 _ (hp' i m q eq em)
      | refine .func (fun n a => acc' n (acc n a)) (fun i p q eq ep => ?_) (iht.2 _ ht')
        obtain ⟨m, em⟩ := at_some acc eq
        exact (ihp i m q eq em).1 _ (hp' i p m em ep)

theorem Keeps.trans {H : Hier} {Δ : Env} {s t u : Ty} (h : Keeps H Δ s t) (h' : Keeps H Δ t u) :
    Keeps H Δ s u := h.trans_both.1 u h'

/-- The least type above others is one type. -/
theorem IsLeast.unique {le : Ty → Ty → Prop} {P : Ty → Prop} {s t : Ty}
    (anti : le s t → le t s → s = t) (h : IsLeast le P s) (h' : IsLeast le P t) : s = t :=
  anti (h.2 t h'.1) (h'.2 s h.1)

end Types
