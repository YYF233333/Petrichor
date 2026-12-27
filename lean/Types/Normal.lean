module

public import Types.Ty
import all Types.Ty

public section

/-
The normal form of function types, and substitution.

Equality of `Ty` is the spec's identity of types (02:186-189) for types whose
functions are in normal form. `Ty.mkFunc`, `TyN.ty` and `Ty.subst` give only
such types, proved here. Whatever makes a type in another way, such as a
decoder, has to call `Ty.mkFunc`; `ShapedTy` contains the condition, and a
theorem that needs it takes `ShapedTy` as a premise.
-/

namespace Types

/-! ## Dropping optional parameters that repeat the variadic tail -/

theorem dropTail_map (f : Ty → Ty) (r : Ty) (ts : List Ty) :
    dropTail (f r) ((dropTail r ts).map f) = dropTail (f r) (ts.map f) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases h : dropTail r ts with
    | nil =>
      have e : dropTail (f r) (ts.map f) = [] := by rw [← ih, h]; rfl
      by_cases c : t = r <;> simp [dropTail, h, e, c]
    | cons u us =>
      rw [h] at ih
      simp only [dropTail, h, List.map_cons] at ih ⊢
      rw [ih]

theorem dropTail_getLast (r : Ty) (ts : List Ty) : (dropTail r ts).getLast? ≠ some r := by
  induction ts with
  | nil => simp [dropTail]
  | cons t ts ih =>
    cases h : dropTail r ts with
    | nil => by_cases c : t = r <;> simp [dropTail, h, c]
    | cons u us => rw [h] at ih; simpa [dropTail, h] using ih

theorem dropTail_of_getLast (r : Ty) (ts : List Ty) (h : ts.getLast? ≠ some r) :
    dropTail r ts = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases ts with
    | nil => simp_all [dropTail]
    | cons u us =>
      have e := ih (by simpa using h)
      rw [dropTail, e]

/-- What is dropped is a run of `r`s at the end. -/
theorem dropTail_append (r : Ty) (ts : List Ty) :
    ∃ n, ts = dropTail r ts ++ List.replicate n r := by
  induction ts with
  | nil => exact ⟨0, rfl⟩
  | cons t ts ih =>
    obtain ⟨n, e⟩ := ih
    cases h : dropTail r ts with
    | nil =>
      rw [h, List.nil_append] at e
      by_cases c : t = r
      · exact ⟨n + 1, by simp [dropTail, h, c, List.replicate_succ, ← e]⟩
      · exact ⟨n, by simp [dropTail, h, c, ← e]⟩
    | cons u us => exact ⟨n, by simp only [dropTail, h]; rw [h] at e; rw [e]; rfl⟩

/-- The signature as its normal form holds it. -/
def FuncSig.norm (s : FuncSig) : FuncSig :=
  match s.rest with
  | none => s
  | some r => { s with opt := dropTail r s.opt }

theorem FuncSig.norm_accepts (s : FuncSig) (n : Nat) : s.norm.Accepts n ↔ s.Accepts n := by
  unfold FuncSig.norm
  split
  · rfl
  · simp_all [FuncSig.Accepts]

theorem FuncSig.norm_at (s : FuncSig) (i : Nat) : s.norm.at i = s.at i := by
  unfold FuncSig.norm
  split
  · rfl
  · rename_i r h
    obtain ⟨n, e⟩ := dropTail_append r s.opt
    have : s.req ++ s.opt = (s.req ++ dropTail r s.opt) ++ List.replicate n r := by
      rw [List.append_assoc, ← e]
    simp only [FuncSig.at, h, this]
    by_cases c : i < (s.req ++ dropTail r s.opt).length
    · rw [List.getElem?_append_left c]
    · rw [List.getElem?_append_right (Nat.le_of_not_lt c),
        List.getElem?_eq_none (Nat.le_of_not_lt c), List.getElem?_replicate]
      generalize i - (s.req ++ dropTail r s.opt).length = k
      by_cases d : k < n <;> simp [d]

/-! ## Substitution in a view and in its type -/

def Subst.ty (σ : Subst SigNames) : Subst Unit := σ.map fun a => (a.1, a.2.ty)

theorem Subst.ty_get (σ : Subst SigNames) (p : TypeParamId) : σ.ty.get p = (σ.get p).ty := by
  induction σ with
  | nil => rfl
  | cons a σ ih =>
    obtain ⟨q, v⟩ := a
    simp only [Subst.get, Subst.ty, List.map_cons, List.lookup_cons] at ih ⊢
    cases p == q with
    | true => rfl
    | false => exact ih

theorem replace_mkFunc (σ : Subst Unit) (a : Bool) (ps qs : List Ty) (r : Option Ty) (t : Ty) :
    TyN.replace Ty.mkFunc σ (Ty.mkFunc a ps qs r t) =
      Ty.mkFunc a (ps.map (TyN.replace Ty.mkFunc σ)) (qs.map (TyN.replace Ty.mkFunc σ))
        (r.map (TyN.replace Ty.mkFunc σ)) (TyN.replace Ty.mkFunc σ t) := by
  cases r with
  | none => simp [Ty.mkFunc, TyN.replace, TyN.replaces_eq_map, TyN.replace?]
  | some r => simp [Ty.mkFunc, TyN.replace, TyN.replaces_eq_map, TyN.replace?, dropTail_map]

theorem View.agree_ty (v : View) : ∀ w, (View.agree v w).ty = v.ty := by
  induction v using TyN.rec
    (motive_2 := fun vs => ∀ ws, TyN.tys (View.agrees vs ws) = TyN.tys vs)
    (motive_3 := fun v => ∀ w, TyN.ty? (View.agree? v w) = TyN.ty? v) with
  | nil => rename_i ws; cases ws <;> rfl
  | cons v vs h h' => rename_i ws; cases ws <;> simp [View.agrees, TyN.tys, h, h']
  | none => rename_i w; cases w <;> rfl
  | some v h => rename_i w; cases w <;> simp [View.agree?, TyN.ty?, h]
  | _ => intro w; cases w <;> simp_all [View.agree, TyN.ty]

theorem dropNamed_ty (r : View) (ts : List View) :
    TyN.tys (dropNamed r ts).1 = dropTail r.ty (TyN.tys ts) ∧ (dropNamed r ts).2.ty = r.ty := by
  induction ts with
  | nil => exact ⟨rfl, rfl⟩
  | cons t ts ih =>
    obtain ⟨a, b⟩ := ih
    simp only [dropNamed, dropTail, TyN.tys]
    rw [← a]
    generalize dropNamed r ts = d at a b
    obtain ⟨us, r'⟩ := d
    cases us with
    | nil =>
      simp only [TyN.tys] at a b ⊢
      split <;> simp_all [TyN.tys, View.agree_ty]
    | cons u us => exact ⟨rfl, b⟩

/-- The view of a function has the function's type. -/
theorem View.mkFunc_ty (a : Bool) (ps qs : List View) (r : Option View) (t : View) :
    (View.mkFunc a ps qs r t).ty = Ty.mkFunc a (TyN.tys ps) (TyN.tys qs) (TyN.ty? r) t.ty := by
  cases r with
  | none => rfl
  | some r =>
    obtain ⟨x, y⟩ := dropNamed_ty r qs
    simp only [View.mkFunc, TyN.ty, TyN.ty?, Ty.mkFunc, x, y]
    rw [dropTail_of_getLast _ _ (dropTail_getLast _ _)]

/-- The type of a view after substitution is the substituted type. -/
theorem View.subst_ty (σ : Subst SigNames) (v : View) : (v.subst σ).ty = v.ty.subst σ.ty := by
  unfold View.subst Ty.subst
  induction v using TyN.rec
    (motive_2 := fun vs =>
      TyN.tys (TyN.replaces View.mkFunc σ vs) = (TyN.tys vs).map (TyN.replace Ty.mkFunc σ.ty))
    (motive_3 := fun v =>
      TyN.ty? (TyN.replace? View.mkFunc σ v) = (TyN.ty? v).map (TyN.replace Ty.mkFunc σ.ty)) with
  | param p => simp [TyN.replace, TyN.ty, Subst.ty_get]
  | func a ps qs r t h₁ h₂ h₃ h₄ => simp only [TyN.replace, TyN.ty, View.mkFunc_ty, replace_mkFunc, h₁, h₂, h₃, h₄]
  | _ => simp_all [TyN.replace, TyN.replaces, TyN.replace?, TyN.ty, TyN.tys, TyN.ty?,
      TyN.replaces_eq_map]

end Types
