import Types.Dec.Cap

/-
Proofs that the functions of Types/Dec/Cap.lean decide their relations are not
written yet: problem P41. What stands here is a step towards them.
-/

namespace Types

/-- The needs of a declaration as such, for each capability. -/
abbrev NeedTable := DeclId → Facet → List Need

/-- The struct or enum that `asks` answers `fields` for. -/
def Ty.declOf : Ty → DeclId
  | .struct_ s _ => s
  | .enum_ (.script d) _ => d
  | _ => default

/-- A type argument is smaller than the type it stands in. -/
theorem get_size (ps : List TypeParam) (args : List Ty) (p : TypeParamId) {n : Nat}
    (h : sizeOf args < n) (h' : sizeOf (TyN.param p : Ty) < n) : sizeOf ((Subst.of ps args).get p) < n := by
  unfold Subst.get
  split
  · rename_i t e
    have : t ∈ args := by
      have : ∀ l : List (TypeParamId × Ty), l.lookup p = some t → (p, t) ∈ l := by
        intro l h
        induction l with
        | nil => cases h
        | cons a l ih =>
          rw [List.lookup_cons] at h
          split at h
          · rename_i b; cases h; simp only [beq_iff_eq] at b; subst b; exact .head _
          · exact .tail _ (ih h)
      exact (List.of_mem_zip (this _ e)).2
    have := List.sizeOf_lt_of_mem this
    omega
  · exact h'

/-- `ReadsNeed T P t r`: reading the table gives the need `r`. Recursion is on the
size of `t` only (parts and type arguments are smaller). -/
inductive ReadsNeed (H : Hier) (T : NeedTable) : Facet → Ty → Need → Prop where
  | never {P t} : H.asks P t = .no → ReadsNeed H T P t .never
  | param P p : ReadsNeed H T P (.param p) (.of p P)
  | part {P Q t u ps r} : H.asks P t = .parts ps → (Q, u) ∈ ps → ReadsNeed H T Q u r → ReadsNeed H T P t r
  | field {P t ps args tys} : H.asks P t = .fields ps args tys → .never ∈ T t.declOf P → ReadsNeed H T P t .never
  | arg {P Q t ps args tys p r} : H.asks P t = .fields ps args tys → .of p Q ∈ T t.declOf P →
      ReadsNeed H T Q ((Subst.of ps args).get p) r → ReadsNeed H T P t r

/-- One more round over the fields adds nothing. -/
def ClosedNeeds (H : Hier) (T : NeedTable) : Prop :=
  ∀ P t ps args tys, H.asks P t = .fields ps args tys → ∀ f ∈ tys, ∀ r, ReadsNeed H T P (f ()) r →
    r ∈ T t.declOf P

/-- So every need is in a table that is closed. The other direction, and how
many rounds close one, are open. -/
theorem Needs.reads {H : Hier} {T : NeedTable} (c : ClosedNeeds H T) {P t r} (n : Needs H P t r) :
    ReadsNeed H T P t r := by
  induction n with
  | never a => exact .never a
  | param P p => exact .param P p
  | part a m _ ih => exact .part a m ih
  | field a m _ ih => exact .field a (c _ _ _ _ _ a _ m _ ih)
  | arg a m _ _ ih₁ ih₂ => exact .arg a (c _ _ _ _ _ a _ m _ ih₁) ih₂

end Types
