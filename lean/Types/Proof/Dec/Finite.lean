import Types.Dec.Finite

/-
Proofs that the functions of Types/Dec/Finite.lean decide their relations are not
written yet: problem P42. What stands here is a step towards them.
-/

namespace Types

/-- Whether a declaration has a finite value, given which of its type arguments
have one. -/
abbrev FiniteTable := DeclId → List Bool → Bool

mutual
/-- Reads whether `t` is finite off the table. -/
def readFinite (H : Hier) (T : FiniteTable) (Φ : TypeParamId → Bool) : Ty → Bool
  | .param p => Φ p
  | .result a b => readFinite H T Φ a || readFinite H T Φ b
  | .record _ ts => (readAll H T Φ ts).all id
  | .struct_ s as => T s (readAll H T Φ as)
  | .enum_ (.script d) as => H.isPlainEnum (.script d) || T d (readAll H T Φ as)
  | .enum_ e _ => H.isPlainEnum e
  | t => t.isLeaf
def readAll (H : Hier) (T : FiniteTable) (Φ : TypeParamId → Bool) : List Ty → List Bool
  | [] => []
  | t :: ts => readFinite H T Φ t :: readAll H T Φ ts
end

theorem readAll_eq (H T Φ) (ts : List Ty) : readAll H T Φ ts = ts.map (readFinite H T Φ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [readAll, ih]

/-- The argFlags a declaration is read with. -/
def argFlags (ps : List TypeParam) (bs : List Bool) (p : TypeParamId) : Bool :=
  (((ps.map (·.id)).zip bs).lookup p).getD false

/-- `T` has every declaration whose fields it makes finite. -/
structure ClosedFinite (H : Hier) (T : FiniteTable) : Prop where
  struct_ : ∀ s e bs, H.struct? s = some e →
    (∀ f ∈ e.fields, readFinite H T (argFlags e.typeParams bs) (H.fieldTy s f.name) = true) → T s bs = true
  enum_ : ∀ d ps cs c bs, H.enum? d = some ⟨ps, .payload cs⟩ → c ∈ cs →
    (∀ f ∈ c.2, readFinite H T (argFlags ps bs) f.2 = true) → T d bs = true

theorem readFinite_subst {H : Hier} {T : FiniteTable} {Δ : Env}
    {Φ : TypeParamId → Bool} {σ : Subst Unit} {Ψ : TypeParamId → Bool} :
    ∀ t : Ty, ShapedTy H Δ t → (∀ p, (Δ.bound? p).isSome = true → readFinite H T Φ (σ.get p) = Ψ p) →
      readFinite H T Φ (t.subst σ) = readFinite H T Ψ t := by
  intro t w h
  induction w with
  | param m => exact h _ m
  | cls | iface | engineEnum => simp [readFinite, Ty.isLeaf]
  | struct_ _ _ _ i => simp only [subst_struct, readFinite, readAll_eq, List.map_map]; congr 1; exact List.map_congr_left i
  | enum_ _ _ _ i => simp only [subst_enum, readFinite, readAll_eq, List.map_map]; congr 2; exact List.map_congr_left i
  | record _ _ _ _ i => simp only [subst_record, readFinite, readAll_eq, List.map_map]; congr 1; exact List.map_congr_left i
  | func => rw [subst_func]; unfold Ty.mkFunc; split <;> simp [readFinite, Ty.isLeaf]
  | result _ _ i j => simp [readFinite, i, j]
  | _ => simp [readFinite, Ty.isLeaf]

theorem lookup_argFlags {f : Ty → Bool} : ∀ (ps : List TypeParam) (args : List Ty), args.length = ps.length →
    ∀ p, ((Env.bound? ps p).isSome = true) → f ((Subst.of ps args).get p) = argFlags ps (args.map f) p := by
  intro ps
  induction ps with
  | nil => intro args _ p h; simp [Env.bound?] at h
  | cons q ps ih =>
    intro args l p h
    cases args with
    | nil => cases l
    | cons a args =>
      by_cases e : p = q.id
      · subst e; simp [Subst.get, Subst.of, argFlags]
      · have := ih args (by simpa using l) p (by simpa [Env.bound?, List.find?_cons, Ne.symm e] using h)
        have e' : (p == q.id) = false := by simpa using e
        simpa [Subst.get, Subst.of, argFlags, List.lookup_cons, e'] using this

/-- So every finite type is read as finite from a table that is closed. The
other direction, and how many rounds close one, are open. -/
theorem Finite.read {H : Hier} (wf : Shaped H) {T : FiniteTable} (c : ClosedFinite H T) {Δ : Env} {Φ : TypeParamId → Bool} {t : Ty}
    (h : Finite H (Φ · = true) t) : ShapedTy H Δ t → readFinite H T Φ t = true := by
  induction h with
  | leaf l => intro _; cases ‹Ty› <;> simp_all [readFinite, Ty.isLeaf]
  | param h => intro _; exact h
  | ok _ ih => intro w; cases w with | result a _ => simp [readFinite, ih a]
  | err _ ih => intro w; cases w with | result _ a => simp [readFinite, ih a]
  | record _ ih => intro w; cases w with | record _ _ _ w => simpa [readFinite, readAll_eq] using fun t m => ih t m (w t m)
  | @plain r as h => intro _; cases r <;> simp_all [readFinite]
  | @struct_ s args e hs _ ih =>
    intro w
    cases w with
    | struct_ hs' l ws =>
      cases hs.symm.trans hs'
      rw [readFinite, readAll_eq]
      refine c.struct_ s e _ hs fun f m => ?_
      obtain ⟨t, ht, wt⟩ := (wf.structs _ _ hs).fields f m
      have e' : H.fieldTy s f.name = t := by simp [Hier.fieldTy, ht]
      have := ih f m (by rw [e']; exact wt.subst (of_shaped l ws))
      rw [e'] at this ⊢
      rwa [readFinite_subst t wt (fun p hp => lookup_argFlags _ _ l p hp)] at this
  | @case d args ps cs k hs m _ ih =>
    intro w
    cases w with
    | enum_ hs' l ws =>
      cases hs.symm.trans hs'
      have : T d (readAll H T Φ args) = true := by
        rw [readAll_eq]
        refine c.enum_ d _ cs k _ hs m fun f mf => ?_
        have wt := (wf.enums _ _ hs).fields cs rfl k m f mf
        have := ih f mf (wt.subst (of_shaped l ws))
        rwa [readFinite_subst _ wt (fun p hp => lookup_argFlags _ _ l p hp)] at this
      simp [readFinite, this]

end Types
