/-
Typing of values and atoms, and primitives.
-/
module

public import CoreK.Proof.Basic
import all CoreK.Syntax
import all CoreK.Value
import all CoreK.Prims
import all CoreK.Check
import all CoreK.Semantics

public section

namespace CoreK

variable {p : Program}

/-! ## Types do not depend on the entries

The lowering fills in the entries of a program whose Σ it has checked. -/

section
variable (es : Array Entry)

theorem subst_entries (ps : List String) (args : List TyId) : ∀ n,
    ({ p with entries := es } : Program).subst ps args n = p.subst ps args n
  | 0 => rfl
  | n + 1 => by
    funext t
    simp only [Program.subst, subst_entries ps args n, Program.tyIdOf]

theorem kindOf_entries (t : TyId) : ({ p with entries := es } : Program).kindOf t = p.kindOf t := by
  have decl (n) (args) : ({ p with entries := es } : Program).declKind n args = p.declKind n args := by
    simp only [Program.declKind, subst_entries]
    rfl
  simp only [Program.kindOf, Program.namedKind, decl]

theorem described_kind {t a : TyId} (h : p.described t = some a) : p.kindOf t = .type := by
  unfold Program.described at h
  split at h
  · rename_i args hb
    simp [Program.kindOf, hb, Program.namedKind, builtinKind]
  · cases h

/-- An operation that no row declares is none that the program lists. -/
@[simp] theorem rowAt_noRef (p : Program) : p.rowAt noRef = none := by rfl

theorem rowVal_entries (q : PrimDecl) (vs : List Value) :
    ({ p with entries := es } : Program).rowVal q vs = p.rowVal q vs := by
  simp only [Program.rowVal, funext (kindOf_entries es), Program.enumNumber]

theorem fieldAt_entries (t : TyId) (x : String) : ({ p with entries := es } : Program).fieldAt t x = p.fieldAt t x := by
  simp only [Program.fieldAt, kindOf_entries]; rfl

theorem making_entries (t : TyId) (x : String) (n : Nat) :
    ({ p with entries := es } : Program).making t x n = p.making t x n := by
  simp only [Program.making, kindOf_entries]

theorem chain_entries (n : String) : ({ p with entries := es } : Program).chain n = p.chain n := by
  have go : ∀ k m, Program.chain.go { p with entries := es } k m = Program.chain.go p k m := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro m
      simp only [Program.chain.go, funext ih]
      rfl
  exact go _ n

theorem ownLeaf_entries (t : TyId) (k : Kind) : ({ p with entries := es } : Program).ownLeaf t k = p.ownLeaf t k := by
  have holds (n) : ({ p with entries := es } : Program).classHolds n = p.classHolds n := by
    simp only [Program.classHolds, chain_entries]
    rfl
  simp only [Program.ownLeaf, holds]
  rfl

theorem visitParts_entries (target : Option TyId) : ∀ n,
    ({ p with entries := es } : Program).visitParts target n = p.visitParts target n
  | 0 => rfl
  | n + 1 => by
    funext path done t
    simp only [Program.visitParts, visitParts_entries target n, kindOf_entries, ownLeaf_entries]

theorem boxed_entries (t : TyId) : ({ p with entries := es } : Program).boxed t = p.boxed t := by
  simp only [Program.boxed, Program.nameOf, visitParts_entries]

theorem owns_entries (t : TyId) : ({ p with entries := es } : Program).owns t = p.owns t := by
  simp only [Program.owns, visitParts_entries]

theorem made_entries (t : TyId) (tag : Option String) (vs : List Value) :
    ({ p with entries := es } : Program).made t tag vs = p.made t tag vs := by
  simp only [Program.made, kindOf_entries, boxed_entries]

theorem ownPos_entries (p : Program) (es : Array Entry) : ({ p with entries := es } : Program).ownPos = p.ownPos := by
  funext tys
  simp only [Program.ownPos, owns_entries]

theorem className_entries (t : TyId) : ({ p with entries := es } : Program).className t = p.className t := by
  simp only [Program.className, kindOf_entries]
  rfl

mutual
theorem viewVal_entries (t : TyId) (v : Value) : ({ p with entries := es } : Program).viewVal t v = p.viewVal t v := by
  rw [Program.viewVal, Program.viewVal]
  simp only [Program.deref, kindOf_entries]
  split <;> try rfl
  cases v <;> first | rfl | simp only [viewAll_entries]

private theorem viewAll_entries (ts : List TyId) (v : Value) :
    ({ p with entries := es } : Program).viewAll ts v = p.viewAll ts v := by
  cases ts <;> cases v <;> first | rfl | simp only [Program.viewAll, viewVal_entries, viewAll_entries]
end

end

/-! ## What stands above a class -/

private theorem above_go_seen : ∀ (k : Nat) (front seen : List String), ∀ m ∈ seen ++ front, m ∈ Program.above.go p k front seen
  | 0, _, _, _, hm => hm
  | k + 1, front, seen, m, hm => by
    simp only [Program.above.go]
    split
    · exact hm
    · exact above_go_seen k _ _ m (List.mem_append_left _ hm)

theorem above_self (n : String) : n ∈ p.above n := above_go_seen _ _ _ n (by simp)

/-- What is closed under `supers` and has `front` has all that the search finds from there. -/
private theorem above_go_sub {S : List String} (hS : ∀ m ∈ S, ∀ k ∈ p.supers m, k ∈ S) :
    ∀ (k : Nat) (front seen : List String), (∀ m ∈ seen ++ front, m ∈ S) → ∀ m ∈ Program.above.go p k front seen, m ∈ S
  | 0, _, _, h, m, hm => h m hm
  | k + 1, front, seen, h, m, hm => by
    simp only [Program.above.go] at hm
    split at hm
    · exact h m hm
    · refine above_go_sub hS k _ _ (fun x hx => ?_) m hm
      rcases List.mem_append.mp hx with hx | hx
      · exact h x hx
      · have := (List.mem_filter.mp hx).1
        rw [List.mem_eraseDups] at this
        obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp this
        exact hS y (h y (List.mem_append_right _ hy)) x hxy

/-- What `checkAbove` verifies of the classes and interfaces of the program. -/
structure AboveFacts (p : Program) : Prop where
  closed : ∀ n, (p.isClass n || p.isIface n) = true → ∀ m ∈ p.above n, ∀ k ∈ p.supers m, k ∈ p.above n
  look : ∀ n, (p.isClass n || p.isIface n) = true → ∀ m ∈ p.above n, (p.classRef n).viewOk (p.classRef m) = true

theorem AboveFacts.trans (h : AboveFacts p) {n m k : String} (hn : (p.isClass n || p.isIface n) = true)
    (hm : m ∈ p.above n) (hk : k ∈ p.above m) : k ∈ p.above n :=
  above_go_sub (h.closed n hn) _ _ _ (by simpa using hm) k hk

theorem className_name {t : TyId} {n : String} (h : p.className t = some n) : p.nameOf t = some n := by
  unfold Program.className at h
  split at h
  · exact h
  · cases h

/-! ## Kinds and values -/

theorem kindOf_noRef (h : p.types.size < noRef.toNat) : p.kindOf noRef = .other := by
  have : p.types[noRef.toNat]? = none := by simp; omega
  simp [Program.kindOf, this]

theorem findTy_kind {k : Kind} (h : p.findTy k ≠ noRef) : p.kindOf (p.findTy k) = k := by
  unfold Program.findTy at *
  split
  · rename_i i hi
    have := List.find?_some hi
    exact beq_iff_eq.mp this
  · rename_i hn; simp [hn] at h

theorem subsetTy_ne_noRef (hs : p.types.size < noRef.toNat) {t : TyId} (h : p.subsetTy t = true) :
    t ≠ noRef := by
  intro e; subst e
  simp [Program.subsetTy, Program.plainTy, kindOf_noRef hs] at h

theorem subsetTy_of_base {t : TyId} (hk : (p.kindOf t).isBase = true) : p.subsetTy t = true := by
  cases h : p.kindOf t <;> rw [h] at hk <;> simp only [Kind.isBase, Bool.false_eq_true] at hk <;>
    simp [Program.subsetTy, Program.plainTy, h]

theorem Kind.isLeaf_of_base {k : Kind} (h : k.isBase = true) : k.isLeaf = true := by
  cases k <;> first | rfl | cases h

/-- The shape required of a value in the frame or the store. -/
abbrev Program.Fits (p : Program) (v : Value) (t : TyId) : Prop := p.hasTy v t = true

theorem deref_ref {t a : TyId} (hk : p.kindOf t = .ref a ∨ p.kindOf t = .unowned a) : p.deref t = a := by
  rcases hk with hk | hk <;> simp [Program.deref, hk]

theorem deref_self {t : TyId} (h : ∀ c, p.kindOf t ≠ .ref c ∧ p.kindOf t ≠ .unowned c) : p.deref t = t := by
  unfold Program.deref; split
  · rename_i a ha; exact absurd ha (h a).1
  · rename_i a ha; exact absurd ha (h a).2
  · rfl

theorem deref_leaf {t : TyId} (hk : (p.kindOf t).isLeaf = true) : p.deref t = t :=
  deref_self fun c => by constructor <;> (intro h; rw [h] at hk; cases hk)

/-- What a borrow lends is no borrow and no `Unowned`. -/
theorem isBorrow_ref {t : TyId} (h : p.isBorrow t = true) : ∃ a, p.kindOf t = .ref a ∧ p.deref a = a := by
  unfold Program.isBorrow at h
  split at h
  · rename_i a ha
    refine ⟨a, ha, deref_self fun c => ⟨fun hc => ?_, fun hc => ?_⟩⟩ <;> simp [hc] at h
  · cases h

theorem hasTy_congr {t u : TyId} (h : p.deref t = p.deref u) (v : Value) : p.hasTy v t = p.hasTy v u := by
  cases v <;> simp only [Program.hasTy, h]

/-- A borrow of a value is that value, and so is an `Unowned` of an object. -/
theorem hasTy_ref {v : Value} {t a : TyId} (hk : p.kindOf t = .ref a ∨ p.kindOf t = .unowned a)
    (ha : p.deref a = a) : p.hasTy v t = p.hasTy v a :=
  hasTy_congr (by rw [deref_ref hk, ha]) v

theorem fits_of_ref {v : Value} {t a : TyId} (hk : p.kindOf t = .ref a ∨ p.kindOf t = .unowned a) (h : p.Fits v t) :
    p.Fits v a := by
  by_cases ha : p.deref a = a
  · rwa [Program.Fits, ← hasTy_congr (by rw [deref_ref hk, ha])]
  · obtain ⟨c, hc⟩ : ∃ c, p.kindOf a = .ref c ∨ p.kindOf a = .unowned c := by
      unfold Program.deref at ha
      split at ha
      · exact ⟨_, .inl ‹_›⟩
      · exact ⟨_, .inr ‹_›⟩
      · exact absurd rfl ha
    rcases hc with hc | hc <;>
      cases v <;> simp [Program.Fits, Program.hasTy, deref_ref hk, hc, Value.ofKind] at h

theorem hasTy_leaf {v : Value} {t : TyId} (hk : (p.kindOf t).isLeaf = true) :
    p.hasTy v t = (v.ofKind (p.kindOf t) && p.objectOk v t) := by
  have hd := deref_leaf hk
  cases hk' : p.kindOf t with
  | cls r => cases r <;> cases v <;> simp [Program.hasTy, hd, hk', Value.ofKind, Value.ofRef]
  | _ =>
    simp only [hk', Kind.isLeaf, Bool.false_eq_true] at hk <;>
      cases v <;> simp [Program.hasTy, hd, hk', Value.ofKind]

theorem ofKind_of_fits {v : Value} {t : TyId} {k : Kind} (hk : p.kindOf t = k)
    (hb : k.isLeaf = true) (h : p.Fits v t) : v.ofKind k = true := by
  rw [Program.Fits, hasTy_leaf (by rw [hk]; exact hb), hk, Bool.and_eq_true] at h
  exact h.1

theorem hasTy_ofKind {v : Value} {t : TyId} (hb : (p.kindOf t).isLeaf = true)
    (h : v.ofKind (p.kindOf t) = true) (hc : p.objectOk v t = true) : p.hasTy v t = true := by
  rw [hasTy_leaf hb, h, hc]; rfl

/-- Of a kind that is no class, no value is an object. -/
theorem objectOk_of_kind {v : Value} {k : Kind} (h : v.ofKind k = true) (hk : k.isCls = false) (t : TyId) :
    p.objectOk v t = true := by
  cases v <;> cases k <;> simp_all [Value.ofKind, Kind.isCls, Program.objectOk]

theorem sub_cls {a t : TyId} (hs : p.sub a t = true) :
    (p.kindOf a).isCls = true ∧ (p.kindOf t).isCls = true := by
  replace hs := (Bool.and_eq_true_iff.mp hs).1
  unfold Program.classBelow at hs
  split at hs
  · rename_i m n hm hn
    unfold Program.className at hm hn
    split at hm <;> split at hn <;> simp_all
  · contradiction

/-- What is an object of type `a` is one of type `t`. -/
abbrev Program.Up (p : Program) (a t : TyId) : Prop := ∀ o n, p.isOf o n a = true → p.isOf o n t = true

/-- A view keeps the object, and the binding where `t`'s values carry one. -/
theorem fits_view {v : Value} {a t : TyId} {ra rt : Ref} (ha : p.kindOf a = .cls ra) (ht : p.kindOf t = .cls rt)
    (hr : ra.viewOk rt = true) (ho : p.owns t = true ∨ p.owns a = false) (up : p.Up a t) (h : p.Fits v a) :
    p.Fits (p.viewVal t v) t := by
  rw [Program.Fits, hasTy_leaf (by rw [ha]; rfl), ha, Bool.and_eq_true] at h
  obtain ⟨hv, hc⟩ := h
  have keep (o : UInt64) (h : (!isCounted o || p.owns a) = true) : (!isCounted o || p.owns t) = true := by
    rcases ho with ho | ho <;> simp_all
  have hd := deref_leaf (show (p.kindOf t).isLeaf = true by rw [ht]; rfl)
  refine hasTy_ofKind (by rw [ht]; rfl) ?_ ?_
  · rw [ht]
    replace hv : v.ofRef ra = true := hv
    change (p.viewVal t v).ofRef rt = true
    rw [Program.viewVal, hd, ht]
    cases ra <;> cases rt <;> simp only [Ref.viewOk, Bool.false_eq_true] at hr <;> cases v <;>
      simp only [Value.ofRef, Bool.false_eq_true, Value.unbind] at hv ⊢
  · rw [Program.viewVal, hd, ht]
    cases v with
    | obj o => cases rt <;> exact keep o hc
    | bound o b n =>
      have hc := Bool.and_eq_true_iff.mp hc
      cases rt <;> first | exact keep o hc.1 | exact Bool.and_eq_true_iff.mpr ⟨keep o hc.1, up o n hc.2⟩
    | _ => cases rt <;> rfl

/-- `view` makes no value of parts. -/
theorem making_view (t : TyId) (n : Nat) : p.making t "view" n = none := by
  have name (tag : String) : ("view" == makeName tag) = false := by
    refine beq_eq_false_iff_ne.mpr fun h => ?_
    unfold makeName at h
    split at h
    · simp at h
    · have := congrArg (·.toList.head?) h
      simp [String.toList_append] at this
  have never (arms : List (String × List TyId)) : arms.find? (fun a => "view" == makeName a.1) = none :=
    List.find?_eq_none.mpr fun a _ => by simp [name]
  unfold Program.making
  split <;> first | (rw [never]; rfl) | simp [name]

theorem bareBox_kind {t : TyId} (h : (p.bareBox t).isSome = true) : p.kindOf t = .handle := by
  unfold Program.bareBox at h
  split at h
  · rename_i n args ht
    split at h
    · rename_i hn
      simp only [Bool.and_eq_true, beq_iff_eq] at hn
      simp only [Program.kindOf, ht]
      simp [hn.1, Program.namedKind, builtinKind]
    · cases h
  · cases h

theorem funcView_kind {a t : TyId} (h : p.funcView a t = true) : p.kindOf a = .handle ∧ p.kindOf t = .handle := by
  unfold Program.funcView at h
  split at h
  · rename_i ha ht
    exact ⟨by simp [Program.kindOf, ha], by simp [Program.kindOf, ht]⟩
  · cases h

theorem view_types {a t : TyId} (h : p.valueView a t = true) : p.viewType a = true ∧ p.viewType t = true :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1

theorem viewType_lent {t : TyId} (h : p.viewType t = true) : p.lent t = false := by
  cases hk : p.kindOf t <;> simp_all [Program.viewType, Program.lent, Program.borrowish]

mutual
private theorem viewVal_same {v : Value} {t : TyId} (h : p.Fits v t) : p.viewVal t v = v := by
  rw [Program.viewVal]; split
  · rename_i hk
    cases v <;> first | rfl | simp [Program.Fits, Program.hasTy, hk, Value.ofKind, Value.ofRef] at h
  · rename_i arms hk
    cases v <;> try rfl
    rename_i tag w
    simp only [Program.Fits, Program.hasTy, hk] at h
    split at h
    · rename_i ts ht
      simp only [ht, Option.getD_some, viewAll_same (Bool.and_eq_true_iff.mp h).2]
    · cases h
  · rfl

private theorem viewAll_same {v : Value} {ts : List TyId} (h : p.hasTyAll v ts = true) : p.viewAll ts v = v := by
  cases ts <;> cases v <;> try rfl
  rw [Program.hasTyAll, Bool.and_eq_true] at h
  rw [Program.viewAll, viewVal_same h.1, viewAll_same h.2]
end

private theorem view_handle {v : Value} {a t : TyId} (ha : p.kindOf a = .handle) (ht : p.kindOf t = .handle)
    (hv : p.Fits v a) : p.Fits (p.viewVal t v) t := by
  have h := ofKind_of_fits ha rfl hv
  rw [Program.viewVal, deref_leaf (by rw [ht]; rfl), ht]
  exact hasTy_ofKind (by rw [ht]; rfl) (by rw [ht]; exact h) (objectOk_of_kind h rfl t)

/-- A view preserves the selected constructor. Its payload may itself contain a view. -/
private theorem view_lookup {xs ys : List (String × List TyId)} {tag : String} {ts : List TyId}
    {r : TyId → TyId → Bool}
    (h : xs.isEqv ys (fun x y => x.1 == y.1 && x.2.isEqv y.2 r) = true)
    (ht : xs.lookup tag = some ts) : ∃ us, ys.lookup tag = some us ∧ ts.isEqv us r = true := by
  induction xs generalizing ys with
  | nil => simp at ht
  | cons x xs ih =>
    obtain ⟨n, as⟩ := x
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨m, bs⟩ := y
      simp only [List.isEqv_cons_cons, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, parts⟩, tail⟩ := h
      cases e : tag == n with
      | true =>
        simp only [List.lookup, e, Option.some.injEq] at ht
        exact ⟨bs, by simp [List.lookup, e], ht ▸ parts⟩
      | false =>
        simp only [List.lookup, e] at ht ⊢
        exact ih tail ht

private theorem fits_parts {r : TyId → TyId → Bool}
    (step : ∀ {a t v}, r a t = true → p.Fits v a → p.Fits (p.viewVal t v) t)
    {as bs : List TyId} {vs : Value} (h : as.isEqv bs r = true) (hv : p.hasTyAll vs as = true) :
    p.hasTyAll (p.viewAll bs vs) bs = true := by
  induction as generalizing bs vs with
  | nil =>
    cases bs with
    | nil => cases vs <;> exact hv
    | cons => cases h
  | cons a as ih =>
    cases bs with
    | nil => cases h
    | cons b bs =>
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp h
      cases vs <;> simp only [Program.hasTyAll, Program.viewAll, Bool.false_eq_true, Bool.and_eq_true] at hv ⊢
      exact ⟨step head hv.1, ih tail hv.2⟩

theorem fits_part {k : Nat} {v : Value} {a t : TyId}
    (obj : ∀ {b u w}, p.sub b u = true → (p.owns u = true ∨ p.owns b = false) →
      p.Fits w b → p.Fits (p.viewVal u w) u)
    (h : p.viewPart k a t = true) (hv : p.Fits v a) : p.Fits (p.viewVal t v) t := by
  induction k generalizing v a t with
  | zero => cases h
  | succ k ih =>
    simp only [Program.viewPart, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    rcases h with rfl | ⟨ho, ((hs | ⟨ha, ht⟩) | ⟨hcov, hs⟩) | hf⟩
    · rwa [viewVal_same hv]
    · exact obj hs ho hv
    · exact view_handle (bareBox_kind ha) (bareBox_kind (ht ▸ ha)) hv
    · split at hs
      · rename_i xs ys ka kt
        have da : p.deref a = a := deref_self fun c => by simp [ka]
        have dt : p.deref t = t := deref_self fun c => by simp [kt]
        have boxes : p.boxed a = false ∧ p.boxed t = false := by
          unfold Program.covariant at hcov
          split at hcov
          · rename_i m _ n _ ha ht
            obtain ⟨rfl, hn⟩ := (show m = n ∧ covariantSum m = true by simpa using hcov)
            simp [Program.boxed, Program.nameOf, ha, ht, hn]
          · cases hcov
        cases v <;> simp only [Program.Fits, Program.hasTy, da, ka, Value.ofKind, boxes.1, Bool.not_false,
          Bool.true_and, Bool.false_and, Bool.false_eq_true] at hv
        rename_i tag w
        cases he : xs.lookup tag with
        | none => simp [he] at hv
        | some ts =>
          obtain ⟨us, hu, parts⟩ := view_lookup hs he
          simp only [he] at hv
          rw [Program.viewVal, dt, kt]
          simp only [hu, Option.getD_some, Program.Fits, Program.hasTy, dt, kt, boxes.2, Bool.not_false, Bool.true_and]
          exact fits_parts (fun h' v' => ih h' v') parts hv
      · cases hs
    · obtain ⟨ka, kt⟩ := funcView_kind hf
      exact view_handle ka kt hv

/-- A view as an `Unowned` of a class is one as the class. -/
theorem fits_view_unowned {v : Value} {t a c : TyId} {ra rc : Ref} (ht : p.kindOf t = .unowned c)
    (ha : p.kindOf a = .cls ra) (hc : p.kindOf c = .cls rc) (hr : ra.viewOk rc = true) (ho : p.owns c = true)
    (up : p.Up a c) (h : p.Fits v a) : p.Fits (p.viewVal t v) t := by
  have hb : p.deref c = c := deref_leaf (by rw [hc]; rfl)
  have same : p.viewVal t v = p.viewVal c v := by
    rw [Program.viewVal, Program.viewVal, deref_ref (.inr ht), hb]
  rw [Program.Fits, same, hasTy_ref (.inr ht) hb]
  exact fits_view ha hc hr (.inl ho) up h

theorem fits_deref {v : Value} {t : TyId} (hb : p.deref (p.deref t) = p.deref t) (h : p.Fits v t) :
    p.Fits v (p.deref t) := by
  rwa [Program.Fits, hasTy_congr (t := p.deref t) (u := t) hb]

theorem hasTy_full {v : Value} {t a : TyId} (hk : p.kindOf t = .opt a) : p.hasTy (.full v) t = p.hasTy v a := by
  simp [Program.hasTy, Program.deref, hk]

theorem fits_empty {t a : TyId} (hk : p.kindOf t = .opt a) : p.Fits .empty t := by
  simp [Program.Fits, Program.hasTy, Program.deref, hk]

/-- A value of a kind that is no class has the types of that kind. -/
theorem fits_plain {v : Value} {t : TyId} {k : Kind} (hk : p.kindOf t = k) (h : v.ofKind k = true)
    (hb : k.isLeaf = true) (hc : k.isCls = false) : p.Fits v t :=
  hasTy_ofKind (hk ▸ hb) (hk ▸ h) (objectOk_of_kind h hc t)

theorem subsetTy_of_plain {t : TyId} (h : p.plainTy t = true) : p.subsetTy t = true := by
  unfold Program.subsetTy
  split <;> first | exact h | (rename_i hk; simp [Program.plainTy, hk] at h)

theorem deref_plain {t : TyId} (h : p.plainTy t = true) : p.deref t = t :=
  deref_self fun c => by constructor <;> (intro hk; simp [Program.plainTy, hk] at h)

theorem subsetTy_of_borrow {t : TyId} (h : p.isBorrow t = true) : p.subsetTy t = true := by
  obtain ⟨a, ha, -⟩ := isBorrow_ref h
  simpa [Program.subsetTy, ha] using h

theorem opt_payload {t a : TyId} (hk : p.kindOf t = .opt a) (hs : p.subsetTy t = true) :
    p.subsetTy a = true ∧ ∀ v, p.Fits (.full v) t ↔ p.Fits v a := by
  refine ⟨?_, fun v => by rw [Program.Fits, hasTy_full hk]⟩
  simp only [Program.subsetTy, hk, Bool.or_eq_true] at hs
  exact hs.elim subsetTy_of_plain subsetTy_of_borrow

theorem fits_opt {v : Value} {t a : TyId} (hk : p.kindOf t = .opt a) (h : p.Fits v t) :
    v = .empty ∨ ∃ w, v = .full w ∧ p.Fits w a := by
  cases v with
  | empty => exact .inl rfl
  | full w => exact .inr ⟨w, rfl, by rwa [Program.Fits, hasTy_full hk] at h⟩
  | _ => simp [Program.Fits, Program.hasTy, Program.deref, hk, Value.ofKind] at h

theorem Lit.fits_value {l : Lit} {k : Kind} (h : l.fits k = true) :
    ∃ v, l.value = some v ∧ v.ofKind k = true ∧ k.isLeaf = true ∧ k.isCls = false := by
  unfold Lit.fits at h
  split at h <;> first | exact ⟨_, rfl, rfl, rfl, rfl⟩ | cases h

theorem fits_lit {l : Lit} {t : TyId} (h : l.fits (p.kindOf t) = true) :
    ∃ v, l.value = some v ∧ p.Fits v t := by
  obtain ⟨v, hv, hk, hb, hc⟩ := Lit.fits_value h
  exact ⟨v, hv, hasTy_ofKind hb hk (objectOk_of_kind hk hc t)⟩

/-! ## Products -/

/-- `vs` are values of the types `ts`, one by one. -/
theorem hasTyAll_product : ∀ {vs : List Value} {ts : List TyId},
    p.hasTyAll (.product vs) ts = p.hasTys vs ts
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | v :: vs, t :: ts => by simp only [Value.product, Program.hasTyAll, Program.hasTys, hasTyAll_product]

theorem hasTys_items : ∀ {v : Value} {ts : List TyId}, p.hasTyAll v ts = true → p.hasTys v.items ts = true ∧ v = .product v.items
  | .unit, [], _ => ⟨rfl, rfl⟩
  | .pair v w, t :: ts, h => by
    simp only [Program.hasTyAll, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := hasTys_items h.2
    exact ⟨by simp only [Value.items, Program.hasTys, h.1, h1, Bool.and_self], by rw [Value.items, Value.product, ← h2]⟩

theorem tokens_product : ∀ vs : List Value, (Value.product vs).tokens = vs.flatMap Value.tokens
  | [] => rfl
  | v :: vs => by simp only [Value.product, Value.tokens, tokens_product vs, List.flatMap_cons]

theorem hasTyEach_product {t : TyId} : ∀ {vs : List Value},
    p.hasTyEach (.product vs) t = p.hasTys vs (List.replicate vs.length t)
  | [] => rfl
  | v :: vs => by
    simp only [Value.product, Program.hasTyEach, List.length_cons, List.replicate_succ, Program.hasTys, hasTyEach_product]

/-- A value of a product type is made of values of its parts' types. -/
theorem fits_prod {v : Value} {t : TyId} {ts : List TyId} (hk : p.kindOf t = .prod ts) (h : p.Fits v t) :
    p.hasTys v.items ts = true := by
  cases v <;> simp only [Program.Fits, Program.hasTy, Program.deref, hk, Value.ofKind, Bool.false_and,
    Bool.false_eq_true] at h
  split at h
  · rename_i e
    cases e
    obtain ⟨-, h1, h2⟩ := (by simpa only [Bool.and_eq_true] using h : _ ∧ _ ∧ _)
    simp only [Value.items, Program.hasTys, h1, (hasTys_items h2).1, Bool.and_self]
  · cases h
  · exact (hasTys_items (Bool.and_eq_true_iff.mp h).2).1

/-- The payload of a tag is made of parts of the type. -/
theorem armsOf_parts {t : TyId} {arms : List (String × List TyId)} {tag : String} {ts : List TyId}
    (ha : p.armsOf t = some arms) (hl : arms.lookup tag = some ts) : ∀ u ∈ ts, u ∈ (p.kindOf t).parts := by
  have mem : (tag, ts) ∈ arms := by
    obtain ⟨a, b, he, -⟩ := List.lookup_eq_some_iff.mp hl
    rw [he]; exact List.mem_append_right _ (List.mem_cons_self ..)
  unfold Program.armsOf at ha
  split at ha <;> first | cases ha | skip
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  · rename_i a hk
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [hk, Kind.parts]
  · rename_i hk
    exact fun u hu => by rw [hk]; exact List.mem_flatMap.mpr ⟨_, mem, hu⟩
  · simp only [List.mem_singleton, Prod.mk.injEq] at mem
    obtain ⟨-, rfl⟩ := mem; simp
  · rename_i ts' hk
    simp only [List.mem_singleton, Prod.mk.injEq] at mem
    obtain ⟨-, rfl⟩ := mem
    exact fun u hu => by rw [hk]; exact hu

theorem lent_entries (es : Array Entry) (t : TyId) : ({ p with entries := es } : Program).lent t = p.lent t := by
  simp only [Program.lent, Program.borrowish, kindOf_entries]

/-- A value of a type with tags: its tag is one of them, its payload fits, is
made of its parts, and has to release what it has. -/
theorem fits_arms {v : Value} {t : TyId} {arms : List (String × List TyId)} (ha : p.armsOf t = some arms)
    (h : p.Fits v t) : ∃ tag ws ts, caseTag v = some (tag, ws) ∧ arms.lookup tag = some ts ∧
      p.hasTys ws ts = true ∧ v.tokens = v.shell ++ ws.flatMap Value.tokens ∧ ∀ u ∈ ts, u ∈ (p.kindOf t).parts := by
  unfold Program.armsOf at ha
  split at ha <;> first | cases ha | skip
  · rename_i hk
    have := ofKind_of_fits hk rfl h
    cases v <;> first | cases this | skip
    rename_i b
    cases b <;> exact ⟨_, [], [], rfl, rfl, rfl, rfl, by simp⟩
  · rename_i a hk
    rcases fits_opt hk h with rfl | ⟨w, rfl, hw⟩
    · exact ⟨_, [], [], rfl, rfl, rfl, rfl, by simp⟩
    · exact ⟨_, [w], [a], rfl, rfl, by simpa [Program.hasTys] using hw, by simp [Value.tokens, Value.shell], by simp [hk, Kind.parts]⟩
  · rename_i hk
    have parts {tag : String} {ts} (hl : arms.lookup tag = some ts) : ∀ u ∈ ts, u ∈ (p.kindOf t).parts :=
      armsOf_parts (arms := arms) (by simp [Program.armsOf, hk]) hl
    cases v <;> simp only [Program.Fits, Program.hasTy, Program.deref, hk, Value.ofKind, Bool.false_and,
      Bool.false_eq_true] at h
    · split at h
      · rename_i ts hl
        obtain ⟨hw, e⟩ := hasTys_items (Bool.and_eq_true_iff.mp h).2
        exact ⟨_, _, ts, rfl, hl, hw, by simp only [Value.tokens, Value.shell, List.nil_append]; rw [e, tokens_product, ← e], parts hl⟩
      · cases h
    · rename_i tag w
      cases tag with
      | none => simp at h
      | some tag =>
        cases hl : arms.lookup tag with
        | none => simp [hl] at h
        | some ts =>
          have hh : p.hasTyAll w ts = true := by simpa [hl] using (Bool.and_eq_true_iff.mp h).2
          obtain ⟨hw, e⟩ := hasTys_items hh
          exact ⟨_, _, ts, rfl, hl, hw, by simp only [Value.tokens, Value.shell, List.singleton_append]; rw [e, tokens_product, ← e], parts hl⟩
  · rename_i hk
    have := ofKind_of_fits hk rfl h
    cases v <;> first | cases this | skip
    exact ⟨_, [], [], rfl, rfl, rfl, rfl, by simp⟩
  · rename_i ts hk
    cases v <;> simp only [Program.Fits, Program.hasTy, Program.deref, hk, Value.ofKind, Bool.false_and,
      Bool.false_eq_true] at h
    split at h
    · rename_i u us e
      cases e
      have h := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
      obtain ⟨hw, e⟩ := hasTys_items h.2
      refine ⟨_, _, _, rfl, rfl, by simp only [Program.hasTys, h.1, hw, Bool.and_self], ?_, by simp [hk, Kind.parts]⟩
      simp only [Value.tokens, Value.shell, List.nil_append, List.flatMap_cons]
      congr 1
      rw [e, tokens_product, ← e]
    · cases h
    · rename_i tag w
      obtain ⟨hw, e⟩ := hasTys_items (Bool.and_eq_true_iff.mp h).2
      have et : tag = none := by simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
      subst tag
      exact ⟨_, _, _, rfl, rfl, hw, by simp only [Value.tokens, Value.shell, List.singleton_append]; rw [e, tokens_product, ← e], by simp [hk, Kind.parts]⟩

/-! ## What a type that carries no holding lets a value have -/

theorem owns_of_leaf {t : TyId} (h : p.ownLeaf t (p.kindOf t) = true) : p.owns t = true := by
  simp [Program.owns, Program.visitParts, h]

theorem owns_of_no_parts {t : TyId} (h : (p.kindOf t).parts = []) : p.owns t = p.ownLeaf t (p.kindOf t) := by
  cases hl : p.ownLeaf t (p.kindOf t) <;> simp [Program.owns, Program.visitParts, hl, h]
  split <;> rfl

private theorem visit_free {target : TyId} : ∀ n path done t seen,
    p.visitParts none n path done t = some seen →
    p.visitParts (some target) n path done t = some seen
  | 0, _, _, _, _, h => by cases h
  | n + 1, path, done, t, seen, h => by
    simp only [Program.visitParts, Option.isNone_none, Bool.true_and, Option.isNone_some,
      Bool.false_and, Bool.false_eq_true, ite_false, Option.all_none] at h ⊢
    split at h
    · simp_all
    · rename_i hd
      rw [ite_eq_right hd]
      split at h
      · contradiction
      · rename_i hp
        rw [ite_eq_right hp]
        split at h
        · contradiction
        · obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h
          suffices fold : ∀ (us acc result : List TyId),
              us.foldlM (p.visitParts none n (t :: path)) acc = some result →
              us.foldlM (p.visitParts (some target) n (t :: path)) acc = some result by
            rw [fold _ _ _ hx]; rfl
          intro us
          induction us with
          | nil => exact fun _ _ h => h
          | cons u us ih =>
            intro acc result h
            simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
            obtain ⟨next, first, rest⟩ := h
            exact ⟨next, visit_free n _ _ _ _ first, ih _ _ rest⟩

theorem owns_of_boxed {t : TyId} (h : p.boxed t = true) : p.owns t = true := by
  unfold Program.owns
  cases e : p.visitParts none (p.types.size + 1) [] [] t with
  | none => rfl
  | some seen => simp [Program.boxed, visit_free (target := t) _ _ _ _ _ e] at h

theorem owns_ref {t a : TyId} (hk : p.kindOf t = .ref a ∨ p.kindOf t = .unowned a) : p.owns t = false := by
  rcases hk with hk | hk <;> rw [owns_of_no_parts (by rw [hk]; rfl), hk] <;> rfl

/-- What `checkSigma` verifies of the types: `p.owns` is closed, and parts are
plain values. -/
structure PartFacts (p : Program) : Prop where
  owns : ∀ t, p.owns t = false → ∀ u ∈ (p.kindOf t).parts, p.owns u = false
  ok : ∀ t, ∀ u ∈ (p.kindOf t).parts, p.partOk (p.kindOf t) u = true

theorem PartFacts.plain (h : PartFacts p) {t u : TyId} (hu : u ∈ (p.kindOf t).parts)
    (ht : p.lent t = false) : p.lent u = false := by
  have ok := h.ok t u hu
  unfold Program.partOk at ok
  unfold Program.lent Program.borrowish at ht ⊢
  cases hk : p.kindOf t <;> simp_all [Kind.parts] <;> cases hku : p.kindOf u <;> simp_all

/-- A text, a value with an identity and a `Variant` have types that carry a
holding for themselves. -/
theorem ownLeaf_of_form {v : Value} {t : TyId} (h : v.ofKind (p.kindOf t) = true)
    (hv : (∃ k s, v = .text k s) ∨ (∃ n, v = .handle n) ∨ ∃ w, v = .variant w) : p.ownLeaf t (p.kindOf t) = true := by
  cases hk : p.kindOf t with
  | cls r =>
    cases r with
    | task => rfl
    | object | bound => rw [hk] at h; rcases hv with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h
  | text | handle | variant | other => rfl
  | _ => rw [hk] at h; rcases hv with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h

theorem deref_of_plain {t : TyId} (h : p.lent t = false) : p.deref t = t := by
  unfold Program.deref; split <;> simp_all [Program.lent, Program.borrowish]

private theorem free (hs : PartFacts p) (v : Value) :
    (∀ t, p.Fits v t → p.lent t = false → p.owns t = false → v.tokens = []) ∧
    ∀ ts, p.hasTyAll v ts = true → (∀ t ∈ ts, p.lent t = false ∧ p.owns t = false) → v.tokens = [] := by
  have none {w : Value} (h : ∀ ts, p.hasTyAll w ts = false) (ts) (ht : p.hasTyAll w ts = true) : w.tokens = [] := by
    rw [h ts] at ht; cases ht
  have leaf {w : Value} {t : TyId} (hv : (∃ k s, w = .text k s) ∨ (∃ n, w = .handle n) ∨ ∃ u, w = .variant u)
      (h : w.ofKind (p.kindOf (p.deref t)) && p.objectOk w (p.deref t) = true) (hb : p.lent t = false)
      (ho : p.owns t = false) : w.tokens = [] := by
    rw [deref_of_plain hb, Bool.and_eq_true] at h
    rw [owns_of_leaf (ownLeaf_of_form h.1 hv)] at ho; cases ho
  induction v with
  | full w ih =>
    refine ⟨fun t h hb ho => ?_, fun ts ht _ => none (fun _ => rfl) ts ht⟩
    simp only [Program.Fits, Program.hasTy, deref_of_plain hb] at h
    split at h
    · rename_i a hk
      have hu : a ∈ (p.kindOf t).parts := by simp [hk, Kind.parts]
      exact ih.1 a h (hs.plain hu hb) (hs.owns t ho a hu)
    · cases h
  | node tag w =>
    refine ⟨fun t h hb ho => ?_, fun ts ht _ => none (fun _ => rfl) ts ht⟩
    simp only [Program.Fits, Program.hasTy, deref_of_plain hb] at h
    have : p.boxed t = true := by split at h <;> simp_all
    rw [owns_of_boxed this] at ho; cases ho
  | arm tag w ih =>
    refine ⟨fun t h hb ho => ?_, fun ts ht _ => none (fun _ => rfl) ts ht⟩
    simp only [Program.Fits, Program.hasTy, deref_of_plain hb] at h
    split at h
    · rename_i arms hk
      split at h
      · rename_i ts hl
        have hu : ∀ u ∈ ts, u ∈ (p.kindOf t).parts := fun u hu => by
          obtain ⟨a, b, he, -⟩ := List.lookup_eq_some_iff.mp hl
          simp only [hk, Kind.parts, List.mem_flatMap]
          exact ⟨(tag, ts), by simp [he], hu⟩
        exact ih.2 ts (Bool.and_eq_true_iff.mp h).2 fun u h => ⟨hs.plain (hu u h) hb, hs.owns t ho u (hu u h)⟩
      · cases h
    · cases h
  | pair v w ihv ihw =>
    have both {t ts} (h1 : p.hasTy v t = true) (h2 : p.hasTyAll w ts = true)
        (hu : ∀ x ∈ t :: ts, p.lent x = false ∧ p.owns x = false) : (Value.pair v w).tokens = [] := by
      rw [Value.tokens, ihv.1 t h1 (hu t (by simp)).1 (hu t (by simp)).2, ihw.2 ts h2 fun x hx => hu x (by simp [hx])]
      rfl
    refine ⟨fun t h hb ho => ?_, fun ts h ht => ?_⟩
    · simp only [Program.Fits, Program.hasTy, deref_of_plain hb] at h
      split at h
      · rename_i u us hk
        have h := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
        refine both h.1 h.2 fun x hx => ?_
        have hx : x ∈ (p.kindOf t).parts := by simpa [hk, Kind.parts] using hx
        exact ⟨hs.plain hx hb, hs.owns t ho x hx⟩
      · cases h
    · cases ts with
      | nil => cases h
      | cons t ts =>
        rw [Program.hasTyAll, Bool.and_eq_true] at h
        exact both h.1 h.2 ht
  | obj o | bound o =>
    refine ⟨fun t h hb ho => ?_, fun ts ht _ => none (fun _ => rfl) ts ht⟩
    have hc : isCounted o = false := by
      simp only [Program.Fits, Program.hasTy, deref_of_plain hb, Bool.and_eq_true, Program.objectOk, ho,
        Bool.or_false, Bool.not_eq_true'] at h
      first | exact h.2 | exact h.2.1
    simp [Value.tokens, hc]
  | text | handle | variant => exact ⟨fun t h => leaf (by simp) h, fun ts ht _ => none (fun _ => rfl) ts ht⟩
  | seg w =>
    refine ⟨fun t h hb ho => ?_, fun ts ht _ => none (fun _ => rfl) ts ht⟩
    simp only [Program.Fits, Program.hasTy, deref_of_plain hb] at h
    split at h
    · rename_i a hk
      rw [owns_of_leaf (by simp [Program.ownLeaf, hk])] at ho; cases ho
    · cases h
  | _ => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- A value whose type carries no holding, and is no borrow and no `Unowned`, has
nothing to release. So a value that has something has a type that says so, and whoever
gets it takes a holding. -/
theorem tokens_of_free (hs : PartFacts p) {v : Value} {t : TyId} (h : p.Fits v t) (hb : p.lent t = false)
    (ho : p.owns t = false) : v.tokens = [] := (free hs v).1 t h hb ho


theorem hasTys_length : ∀ {vs : List Value} {ts : List TyId}, p.hasTys vs ts = true → vs.length = ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [Program.hasTys] at h; simp [hasTys_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Program.hasTys] at h

theorem hasTys_get : ∀ {vs : List Value} {ts : List TyId}, p.hasTys vs ts = true →
    ∀ j (h1 : j < vs.length) (h2 : j < ts.length), p.hasTy vs[j] ts[j] = true
  | [], [], _, _, h1, _ => by simp at h1
  | v :: vs, t :: ts, h, j, h1, h2 => by
    simp [Program.hasTys] at h
    cases j with
    | zero => simpa using h.1
    | succ j => simpa using hasTys_get h.2 j (by simpa using h1) (by simpa using h2)
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => by simp [Program.hasTys] at h

@[expose] def Program.FitsList (p : Program) (vs : List Value) (ts : List TyId) : Prop :=
  vs.length = ts.length ∧ ∀ j (h1 : j < vs.length) (h2 : j < ts.length), p.Fits vs[j] ts[j]

theorem fitsList_of_hasTys {vs : List Value} {ts : List TyId} (h : p.hasTys vs ts = true) :
    p.FitsList vs ts :=
  ⟨hasTys_length h, fun j h1 h2 => hasTys_get h j h1 h2⟩

theorem hasTys_of_fitsList : ∀ {vs : List Value} {ts : List TyId}, p.FitsList vs ts → p.hasTys vs ts = true
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [Program.FitsList] at h
  | v :: vs, t :: ts, ⟨hl, h⟩ => by
    simp only [Program.hasTys, Bool.and_eq_true]
    exact ⟨h 0 (Nat.succ_pos _) (Nat.succ_pos _), hasTys_of_fitsList ⟨Nat.succ.inj hl, fun j h1 h2 =>
      h (j + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩⟩

/-! ## Atoms -/

theorem evalAtoms_spec {env : Env} : ∀ {as : List Atom} {vs : List Value}, evalAtoms env as = some vs →
    vs.length = as.length ∧ ∀ j (h1 : j < as.length) (h2 : j < vs.length), evalAtom env as[j] = some vs[j]
  | [], vs, h => by simp [evalAtoms] at h; subst h; simp
  | a :: as, vs, h => by
    simp only [evalAtoms] at h
    cases ha : evalAtom env a with
    | none => simp [ha] at h
    | some v =>
      cases hs : evalAtoms env as with
      | none => simp [ha, hs] at h
      | some ws =>
        simp [ha, hs] at h; subst h
        obtain ⟨hl, hg⟩ := evalAtoms_spec hs
        refine ⟨by simp [hl], fun j h1 h2 => ?_⟩
        cases j with
        | zero => simpa using ha
        | succ j => simpa using hg j (by simpa using h1) (by simpa using h2)

theorem evalAtoms_of_get {env : Env} : ∀ {as : List Atom},
    (∀ j (h : j < as.length), ∃ v, evalAtom env as[j] = some v) → ∃ vs, evalAtoms env as = some vs
  | [], _ => ⟨[], rfl⟩
  | a :: as, h => by
    obtain ⟨v, hv⟩ := h 0 (by simp)
    have hv' : evalAtom env a = some v := hv
    obtain ⟨vs, hvs⟩ := evalAtoms_of_get (as := as) (fun j hj => h (j + 1) (by simp; omega))
    exact ⟨v :: vs, by simp [evalAtoms, hv', hvs]⟩

/-! ## Facts -/

@[expose] def Fact.Holds (p : Program) (store : Store) (env : Env) (f : Fact) : Prop :=
  f.test p store env = true

variable {store : Store} {env : Env}

theorem mapM_congr {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.mapM_cons, h a (List.mem_cons_self ..), mapM_congr (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem evalAtoms_mapM (env : Env) (as : List Atom) : evalAtoms env as = as.mapM (evalAtom env) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [evalAtoms, List.mapM_cons, ih]

theorem CArg.value_ofAtom (p : Program) (store : Store) (env : Env) (a : Atom) :
    (CArg.ofAtom a).value p store env = evalAtom env a := by cases a <;> rfl

theorem mapM_lit (p : Program) (store : Store) (env : Env) : ∀ (l : List CArg) (vs : List Value),
    l.mapM CArg.litValue = some vs → l.mapM (CArg.value p store env) = some vs
  | [], vs, h => by simpa using h
  | .lit c :: l, vs, h => by
    simp only [List.mapM_cons, CArg.litValue] at h
    cases hc : c.value with
    | none => simp [hc] at h
    | some v =>
      cases hl : l.mapM CArg.litValue with
      | none => simp [hc, hl] at h
      | some ws =>
        simp only [hc, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        simp [CArg.value, hc, mapM_lit p store env l ws hl, h]
  | .var _ :: _, _, h | .read .. :: _, _, h => by simp [CArg.litValue] at h

theorem Prim.byName_name (q : Prim) : Prim.byName q.name = some q := by
  cases q <;> rfl

theorem Prim.name_nonempty (q : Prim) : q.name.isEmpty = false := by
  cases q <;> rfl

theorem Fn.byName_name (q : Prim) : Fn.byName q.name = some (.ofPrim q) := by
  simp [Fn.byName, Prim.byName_name]

theorem Fn.name_nonempty {n : String} {f : Fn} (h : Fn.byName n = some f) : n.isEmpty = false := by
  cases e : n.isEmpty with
  | false => rfl
  | true =>
    obtain rfl := String.isEmpty_iff.mp e
    have absent : Fn.byName "" = none := by
      simp only [Fn.byName, show Prim.byName "" = none from rfl, Ops.find_empty]; rfl
    exact absurd h (by simp [absent])

theorem Fact.ground_holds {f : Fact} (h : f.ground = true) (p : Program) (store : Store) (env : Env) :
    f.Holds p store env := by
  unfold Fact.ground at h
  split at h
  · rename_i q vs hq hvs
    have hn : f.pred.isEmpty = false := Fn.name_nonempty hq
    simpa only [Fact.Holds, Fact.test, mapM_lit p store env _ vs hvs, predHolds, hn, Bool.false_eq_true,
      ite_false, hq] using h
  · simp at h

theorem Fact.knownIn_holds {known : List Fact} {f : Fact} (h : f.knownIn known = true)
    (hf : ∀ g ∈ known, g.Holds p store env) : f.Holds p store env := by
  simp only [Fact.knownIn, Bool.or_eq_true, List.contains_iff_mem] at h
  exact h.elim (fun hg => Fact.ground_holds hg p store env) (hf f)

theorem knows_holds {cx : Ctx} {b : Nat} {f : Fact} (h : cx.knows b [] f = true)
    (hf : ∀ g ∈ (cx.facts b).toList, g.Holds p store env) : f.Holds p store env := by
  apply Fact.knownIn_holds (known := (cx.facts b).toList) _ hf
  simpa only [Ctx.knows, List.append_nil, Fact.knownIn] using h

theorem factOf_holds_iff {q : Prim} {as : List Atom} (h : (factOf q as).Holds p store env) :
    ∃ vs, evalAtoms env as = some vs ∧ q.eval vs = some (.bool true) := by
  simp only [Fact.Holds, Fact.test, factOf, List.toList_toArray, List.mapM_map, Function.comp_def,
    CArg.value_ofAtom, ← evalAtoms_mapM] at h
  split at h
  · rename_i vs he
    exact ⟨vs, he, by simpa [predHolds, Prim.name_nonempty, Fn.byName_name, Fn.ofPrim] using h⟩
  · contradiction

/-- The direct variables and the slot locators are exactly what a fact reads from the frame. -/
theorem Fact.mem_vars {f : Fact} {y : VarId} :
    y ∈ f.vars ↔ CArg.var y ∈ f.args.toList ∨
      ∃ s ts ls, CArg.read s ts ls ∈ f.args.toList ∧ Atom.var y ∈ ls.toList := by
  rw [Fact.vars, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hy⟩
    cases a with
    | var x => simp only [List.mem_singleton] at hy; exact .inl (hy ▸ ha)
    | read s ts ls =>
      obtain ⟨a, hm, he⟩ := List.mem_filterMap.mp hy
      cases a <;> cases he
      exact .inr ⟨s, ts, ls, ha, hm⟩
    | _ => simp at hy
  · rintro (h | ⟨s, ts, ls, h, hy⟩)
    · exact ⟨.var y, h, List.mem_singleton_self _⟩
    · exact ⟨.read s ts ls, h, List.mem_filterMap.mpr ⟨.var y, hy, rfl⟩⟩

theorem Fact.test_congr {env' : Env} {store' : Store} {f : Fact}
    (he : ∀ y ∈ f.vars, env'.get y = env.get y)
    (hs : ∀ s ts ls, CArg.read s ts ls ∈ f.args.toList → p.readSlot store' s ts = p.readSlot store s ts) :
    f.test p store' env' = f.test p store env := by
  unfold Fact.test
  rw [mapM_congr (g := CArg.value p store env) (fun a ha => ?_)]
  cases a with
  | var y => exact he y (mem_vars.mpr (.inl ha))
  | read s ts ls =>
    simp only [CArg.value, hs s ts ls ha, evalAtoms_mapM]
    rw [mapM_congr (g := evalAtom env) (fun a hm => ?_)]
    cases a with
    | var y => exact he y (mem_vars.mpr (.inr ⟨s, ts, ls, ha, hm⟩))
    | lit _ => rfl
  | _ => rfl

theorem Fact.holds_congr {env' : Env} {f : Fact} (h : f.Holds p store env)
    (he : ∀ y ∈ f.vars, env'.get y = env.get y) : f.Holds p store env' :=
  (Fact.test_congr he (fun _ _ _ _ => rfl)).trans h

/-- Substituting the operands and then testing uses the same values, even inside a read. -/
theorem Pre.test_inst {as : Array Atom} {vs : List Value} (h : evalAtoms env as.toList = some vs)
    (pr : Pre) (p : Program) (store : Store) : (pr.inst as).test p store env = pr.holds p store vs := by
  let atom : PArg → Atom
    | .arg i => as[i]?.getD (.lit .none)
    | .lit l => .lit l
  let arg : PArg → Option Value
    | .arg i => vs[i]?
    | .lit l => l.value
  have ha : ∀ a, evalAtom env (atom a) = arg a := by
    rintro (i | l)
    · obtain ⟨hl, hg⟩ := evalAtoms_spec h
      simp only [Array.length_toList] at hl
      by_cases hi : i < as.size
      · have hi' : i < vs.length := by omega
        have hgi := hg i (by simpa using hi) hi'
        rw [Array.getElem_toList] at hgi
        simpa [atom, arg, Array.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] using hgi
      · have h1 : as[i]? = none := by simp; omega
        have h2 : vs[i]? = none := by simp; omega
        simp [atom, arg, h1, h2, evalAtom, Lit.value]
    · rfl
  simp only [Pre.inst, Fact.test, List.toList_toArray, List.mapM_map, Pre.holds]
  let leaf : PLeaf → Option Value
    | .val a => arg a
    | .read s ts ls => (ls.mapM arg).bind (p.readSlot store s ts)
  rw [mapM_congr (g := leaf) (fun a _ => ?_)]
  · rfl
  cases a with
  | val a => exact (CArg.value_ofAtom p store env (atom a)).trans (ha a)
  | read s ts ls =>
    change (evalAtoms env (ls.map atom).toArray.toList).bind (p.readSlot store s ts) =
      (ls.mapM arg).bind (p.readSlot store s ts)
    simp [evalAtoms_mapM, Function.comp_def, ha]

theorem pres_hold {cx : Ctx} {b : Nat} {as : Array Atom} {vs : List Value} {pres : List Pre}
    (h : pres.all (fun pr => cx.knows b [] (pr.inst as)) = true)
    (hf : ∀ f ∈ (cx.facts b).toList, f.Holds p store env) (he : evalAtoms env as.toList = some vs) :
    pres.all (·.holds p store vs) = true := by
  apply List.all_eq_true.mpr
  intro pr hm
  rw [← Pre.test_inst he]
  exact knows_holds (List.all_eq_true.mp h pr hm) hf

/-- The operands at positions `ks` of atoms that evaluate to `vs`. -/
theorem evalAtoms_pick {env : Env} {as : List Atom} {vs : List Value} (h : evalAtoms env as = some vs) :
    ∀ {ks : List Nat}, (∀ k ∈ ks, k < as.length) →
      evalAtoms env (ks.map fun k => as[k]?.getD (.lit .none)) = some (ks.map fun k => vs.getD k default)
  | [], _ => rfl
  | k :: ks, hk => by
    obtain ⟨hl, hg⟩ := evalAtoms_spec h
    have h1 : k < as.length := hk k (List.mem_cons_self ..)
    have e1 := hg k h1 (by omega)
    simp only [List.map_cons, evalAtoms, List.getElem?_eq_getElem h1, Option.getD_some, e1,
      evalAtoms_pick h (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show k < vs.length by omega)]
    rfl

/-- Every variable in scope at position `i` of block `b` has a value with the required shape. -/
@[expose] def EnvOk (p : Program) (cx : Ctx) (b i : Nat) (env : Env) : Prop :=
  ∀ x, cx.inScope b i x = true → ∃ v, env.get x = some v ∧ p.Fits v (cx.varTy x)

/-- Each payload name has a value. When its type is in the subset,
the value has the required shape. -/
@[expose] def ArmOk (p : Program) (arm : ArmCtx) (env : Env) : Prop :=
  ∀ k (hk : k < arm.size), ∃ v, env.get arm[k].1 = some v ∧ (p.subsetTy arm[k].2 = true → p.Fits v arm[k].2)

theorem ArmOk.empty {env : Env} : ArmOk p #[] env := fun k hk => by simp at hk

theorem atomOk_eval {cx : Ctx} (hcx : cx.p = p) {b i : Nat} {arm : ArmCtx} {env : Env} {a : Atom} {t : TyId}
    (henv : EnvOk p cx b i env) (harm : ArmOk p arm env) (hsub : p.subsetTy t = true)
    (h : cx.atomOk b i arm a t = true) : ∃ v, evalAtom env a = some v ∧ p.Fits v t := by
  subst hcx
  cases a with
  | lit l => exact fits_lit (by simpa [Ctx.atomOk, Ctx.kind] using h)
  | var x =>
    simp only [evalAtom]
    simp only [Ctx.atomOk] at h
    split at h
    · rename_i y u hf
      obtain ⟨hp, k, hk, hk2, -⟩ := Array.find?_eq_some_iff_getElem.mp hf
      have hx : arm[k].1 = x := by rw [hk2]; simpa using hp
      have hu : arm[k].2 = t := by rw [hk2]; simpa using h
      obtain ⟨v, hv, hty⟩ := harm k hk
      rw [hx] at hv; rw [hu] at hty
      exact ⟨v, hv, hty hsub⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨v, hv, hty⟩ := henv x h.1
      exact ⟨v, hv, h.2 ▸ hty⟩

/-- Outside an arm the type need not be one that a payload may have. -/
theorem atomOk_eval_here {cx : Ctx} (hcx : cx.p = p) {b i : Nat} {env : Env} {a : Atom} {t : TyId}
    (henv : EnvOk p cx b i env) (h : cx.atomOk b i #[] a t = true) : ∃ v, evalAtom env a = some v ∧ p.Fits v t := by
  subst hcx
  cases a with
  | lit l => exact fits_lit (by simpa [Ctx.atomOk, Ctx.kind] using h)
  | var x =>
    simp only [Ctx.atomOk, Array.find?_empty, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨v, hv, hty⟩ := henv x h.1
    exact ⟨v, hv, h.2 ▸ hty⟩

theorem atomKindOk_eval {cx : Ctx} (hcx : cx.p = p) {b i : Nat} {env : Env} {a : Atom} {k : Kind}
    (henv : EnvOk p cx b i env) (hb : k.isBase = true)
    (h : cx.atomKindOk b i a k = true) : ∃ v, evalAtom env a = some v ∧ v.ofKind k = true := by
  subst hcx
  cases a with
  | lit l =>
    obtain ⟨v, hv, hk, -⟩ := Lit.fits_value (by simpa [Ctx.atomKindOk] using h)
    exact ⟨v, hv, hk⟩
  | var x =>
    simp only [Ctx.atomKindOk, Bool.and_eq_true, beq_iff_eq, Ctx.kind] at h
    obtain ⟨v, hv, hty⟩ := henv x h.1
    exact ⟨v, hv, ofKind_of_fits h.2 (Kind.isLeaf_of_base hb) hty⟩

theorem atomOk_lendOk {cx : Ctx} {b i : Nat} {a : Atom} {t : TyId}
    (h : cx.atomOk b i #[] a t = true) : cx.lendOk b i a t = true := by
  cases a <;> simp [Ctx.atomOk, Ctx.lendOk] at h ⊢
  · exact ⟨h.1, Or.inl h.2⟩
  · exact h

theorem lendOk_eval {cx : Ctx} (hcx : cx.p = p) {b i : Nat} {env : Env} {a : Atom} {t : TyId} {slot : Bool}
    (henv : EnvOk p cx b i env) (h : cx.lendOk b i a t slot = true) :
    ∃ v, evalAtom env a = some v ∧ p.Fits v t := by
  subst hcx
  cases a with
  | lit l => exact fits_lit (by simpa [Ctx.lendOk, Ctx.kind] using h)
  | var x =>
    simp only [Ctx.lendOk, Ctx.kind, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨v, hv, ht⟩ := henv x h.1
    refine ⟨v, hv, ?_⟩
    rcases h.2 with (rfl | href) | ⟨-, hun⟩
    · exact ht
    · exact fits_of_ref (.inl href) ht
    · exact fits_of_ref (.inr hun) ht

theorem inputOk_eval {cx : Ctx} (hcx : cx.p = p) {b i : Nat} {env : Env} {a : Atom} {t : TyId}
    (henv : EnvOk p cx b i env) (hs : p.subsetTy t = true) (h : cx.inputOk b i a t = true) :
    ∃ v, evalAtom env a = some v ∧ p.Fits v t := by
  simp only [Ctx.inputOk, Ctx.kind, hcx] at h
  split at h
  · rename_i u hk
    obtain ⟨_, e, hu⟩ := isBorrow_ref (p := p) (t := t) (by simpa [Program.subsetTy, hk] using hs)
    obtain rfl := Kind.ref.inj (hk.symm.trans e)
    obtain ⟨v, hv, ht⟩ := lendOk_eval hcx henv h
    refine ⟨v, hv, ?_⟩
    rwa [Program.Fits, hasTy_ref (.inl hk) hu]
  · exact atomOk_eval hcx henv ArmOk.empty hs h

/-- Atoms that each have a value with `P` have a list of such values. -/
theorem atoms_eval_each {env : Env} {as : Array Atom} {P : Nat → Value → Prop}
    (each : ∀ j (hj : j < as.size), ∃ v, evalAtom env as[j] = some v ∧ P j v) :
    ∃ vs, evalAtoms env as.toList = some vs ∧ vs.length = as.size ∧ ∀ j (h : j < vs.length), P j vs[j] := by
  obtain ⟨vs, hvs⟩ := evalAtoms_of_get (env := env) (as := as.toList)
    (fun j hj => by obtain ⟨v, hv, -⟩ := each j (by simpa using hj); exact ⟨v, by simpa using hv⟩)
  obtain ⟨hl, hg⟩ := evalAtoms_spec hvs
  replace hl : vs.length = as.size := by simpa using hl
  refine ⟨vs, hvs, hl, fun j h => ?_⟩
  obtain ⟨v, hv, hp⟩ := each j (hl ▸ h)
  have := hg j (by simpa [hl] using h) h
  rw [Array.getElem_toList, hv] at this
  cases this
  exact hp

/-- Each argument check yields a list of values with the required shapes. -/
theorem atoms_eval_of_typed {env : Env} {as : Array Atom} {ts : Array TyId} (hlen : as.size = ts.size)
    (h : ∀ j, j < as.size → ∃ v, evalAtom env (as[j]?.getD (.lit .none)) = some v ∧
      p.Fits v (ts[j]?.getD noRef)) :
    ∃ vs, evalAtoms env as.toList = some vs ∧ p.FitsList vs ts.toList := by
  have each (j) (hj : j < as.size) : ∃ v, evalAtom env as[j] = some v ∧ p.Fits v (ts[j]?.getD noRef) := by
    have := h j hj
    rwa [Array.getElem?_eq_getElem hj, Option.getD_some] at this
  obtain ⟨vs, hvs, hl, hg⟩ := atoms_eval_each each
  refine ⟨vs, hvs, by simp [hl, hlen], fun j h1 h2 => ?_⟩
  simpa [Array.getElem?_eq_getElem (show j < ts.size by simpa using h2)] using hg j h1

theorem atoms_eval {cx : Ctx} (hcx : cx.p = p) {b i : Nat} {arm : ArmCtx} {env : Env}
    {as : Array Atom} {ts : Array TyId}
    (henv : EnvOk p cx b i env) (harm : ArmOk p arm env) (hlen : as.size = ts.size)
    (hsub : ∀ j (h : j < ts.size), p.subsetTy ts[j] = true)
    (h : ∀ j, j < as.size → cx.atomOk b i arm (as[j]?.getD (.lit .none)) (ts[j]?.getD noRef) = true) :
    ∃ vs, evalAtoms env as.toList = some vs ∧ p.FitsList vs ts.toList := by
  apply atoms_eval_of_typed hlen
  intro j hj
  refine atomOk_eval hcx henv harm ?_ (h j hj)
  simpa [Array.getElem?_eq_getElem (hlen ▸ hj : j < ts.size)] using hsub j (hlen ▸ hj)

/-! ## Primitives -/


theorem Value.hasKinds_of_get : ∀ {vs : List Value} {ks : List Kind}, vs.length = ks.length →
    (∀ j (h1 : j < vs.length) (h2 : j < ks.length), vs[j].ofKind ks[j] = true) → Value.hasKinds vs ks = true
  | [], [], _, _ => rfl
  | v :: vs, k :: ks, hl, h => by
    simp only [Value.hasKinds, Bool.and_eq_true]
    exact ⟨h 0 (by simp) (by simp),
      Value.hasKinds_of_get (by simpa using hl) (fun j h1 h2 => h (j + 1) (by simp; omega) (by simp; omega))⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

end CoreK
