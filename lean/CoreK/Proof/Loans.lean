/-
What a value that is only lent rests on, in a running frame (§8.2.3 point 3).

The check names for each such variable who keeps the value (`Ctx.lender`). Here
that is a statement on the frame: what the value has to release is found with
that one. It holds of every variable in scope, dead loans too: `.held z` says
that the value is within `z`'s, whether or not the frame still has the holding.
Only a use asks for that (`Rel.reaches` in `Stmt.lean`).
-/
module

public import CoreK.Proof.Scope
import all CoreK.Prims
import all CoreK.Check

public section

namespace CoreK

/-- `z` is defined, and not by a statement of block `b` from `i` on. -/
@[expose] def NotAhead (cx : Ctx) (b i : Nat) (z : VarId) : Prop :=
  (∀ j, siteOf cx.ds z = .stmt b j → j < i) ∧ ∀ d j k, siteOf cx.ds z ≠ .arm d j k

/-- A value that rests on `l`, at position `i` of block `b`: what it has to release
is found there. `ok` says that a loan from a slot still counts. -/
@[expose] def Rests (cx : Ctx) (b i : Nat) (env : Env) (lent loans : List Value) (ok : Prop) (l : Option Lender)
    (v : Value) : Prop :=
  v.tokens = [] ∨ match l with
    | none => False
    | some .caller => v.tokens ⊆ lent
    | some (.held z) => NotAhead cx b i z ∧
        (cx.inScope b i z = true → ∀ w, env.get z = some w → v.tokens ⊆ w.tokens ++ lent)
    | some .slot => ok → v.tokens ⊆ loans ++ lent

/-- What the frame knows of a value `v` of type `t` that rests on `l`. -/
structure Backing (cx : Ctx) (b i : Nat) (env : Env) (lent loans : List Value) (ok : Prop) (t : TyId)
    (l : Option Lender) (v : Value) : Prop where
  unowned : ∀ c, cx.p.kindOf t = .unowned c → v.tokens ⊆ lent
  task : cx.p.kindOf t = .ctx → ∀ j, v = .ctx .run j → .handle j ∈ lent
  rests : cx.p.borrowish t = true → Rests cx b i env lent loans ok l v

variable {cx : Ctx} {b i : Nat} {env env' : Env} {lent lent' loans loans' : List Value} {ok ok' : Prop}
  {l : Option Lender} {t : TyId} {v w : Value}

theorem NotAhead.of_scope {z : VarId} (h : cx.inScope b i z = true) : NotAhead cx b i z := by
  constructor
  · intro j hj
    simpa [Ctx.inScope, hj] using h
  · intro d j k e
    rw [not_inScope_arm e] at h; cases h

theorem subset_nil {xs : List Value} (h : xs ⊆ []) : xs = [] := List.eq_nil_of_subset_nil h

theorem Rests.sub (h : Rests cx b i env lent loans ok l v) (hs : w.tokens ⊆ v.tokens) :
    Rests cx b i env lent loans ok l w := by
  rcases h with h | h
  · exact .inl (subset_nil (h ▸ hs))
  refine .inr ?_
  match l, h with
  | some .caller, h => exact hs.trans h
  | some (.held z), h => exact ⟨h.1, fun hz u hu => hs.trans (h.2 hz u hu)⟩
  | some .slot, h => exact fun hk => hs.trans (h hk)

/-- With everything lent for good, it does not matter what a value rests on. -/
theorem Rests.of_lent (h : v.tokens ⊆ lent) (hl : l ≠ none)
    (hz : ∀ z, l = some (.held z) → NotAhead cx b i z) :
    Rests cx b i env lent loans ok l v := by
  refine .inr ?_
  match l, hl, hz with
  | some .caller, _, _ => exact h
  | some (.held z), _, hz => exact ⟨hz z rfl, fun _ _ _ => h.trans (List.subset_append_right ..)⟩
  | some .slot, _, _ => exact fun _ => h.trans (List.subset_append_right ..)

/-- One statement on. -/
theorem Rests.step (h : Rests cx b i env lent loans ok l v) (hl : lent ⊆ lent')
    (hs : l = some .slot → ok' → ok ∧ loans ⊆ loans') (henv : ∀ z, cx.inScope b i z = true → env'.get z = env.get z) :
    Rests cx b (i + 1) env' lent' loans' ok' l v := by
  rcases h with h | h
  · exact .inl h
  refine .inr ?_
  match l, h with
  | some .caller, h => exact h.trans hl
  | some (.held z), h =>
    refine ⟨⟨fun j hj => Nat.lt_succ_of_lt (h.1.1 j hj), h.1.2⟩, fun hz u hu => ?_⟩
    have hz' : cx.inScope b i z = true :=
      (inScope_succ hz).resolve_right fun e => Nat.lt_irrefl _ (h.1.1 i e)
    rw [henv z hz'] at hu
    exact (h.2 hz' u hu).trans (List.append_subset.mpr
      ⟨List.subset_append_left .., hl.trans (List.subset_append_right ..)⟩)
  | some .slot, h =>
    intro hk
    obtain ⟨h1, h2⟩ := hs rfl hk
    exact (h h1).trans (List.append_subset.mpr
      ⟨h2.trans (List.subset_append_left ..), hl.trans (List.subset_append_right ..)⟩)

theorem Backing.step (h : Backing cx b i env lent loans ok t l v) (hl : lent ⊆ lent')
    (hs : l = some .slot → ok' → ok ∧ loans ⊆ loans') (henv : ∀ z, cx.inScope b i z = true → env'.get z = env.get z) :
    Backing cx b (i + 1) env' lent' loans' ok' t l v :=
  ⟨fun c hc => (h.unowned c hc).trans hl, fun hc j hj => hl (h.task hc j hj),
    fun hb => (h.rests hb).step hl hs henv⟩

/-- A value of a type that lends nothing and is no context. -/
theorem Backing.plain (hl : cx.p.lent t = false) (hc : ∀ j, cx.p.kindOf t = .ctx → v ≠ .ctx .run j) :
    Backing cx b i env lent loans ok t l v := by
  simp only [Program.lent, Bool.or_eq_false_iff] at hl
  exact ⟨fun c h => by simp [h] at hl, fun h j e => absurd e (hc j h), fun h => by simp [hl.1] at h⟩

/-- A value with nothing to release rests on nothing. -/
theorem Backing.empty (h : v.tokens = []) (hc : ∀ j, v ≠ .ctx .run j) : Backing cx b i env lent loans ok t l v :=
  ⟨fun _ _ => h ▸ List.nil_subset _, fun _ j hj => absurd hj (hc j), fun _ => .inl h⟩

theorem borrowish_lent {p : Program} {t : TyId} (h : p.borrowish t = true) : p.lent t = true := by
  simp [Program.lent, h]

theorem borrowish_kind {p : Program} {t : TyId} (h : p.borrowish t = true) :
    (∃ a, p.kindOf t = .ref a) ∨ ∃ a c, p.kindOf t = .opt a ∧ p.kindOf a = .ref c := by
  unfold Program.borrowish at h
  dsimp only at h
  split at h
  · rename_i a hk
    split at h
    · rename_i c hc; exact .inr ⟨a, c, hk, hc⟩
    · cases h
  · split at h
    · rename_i c hc; exact .inl ⟨c, hc⟩
    · cases h

/-- The type of a literal lends nothing. -/
theorem Backing.lit {a : Lit} (h : a.fits (cx.p.kindOf t) = true) : Backing cx b i env lent loans ok t l v := by
  refine ⟨fun c hc => ?_, fun hc => ?_, fun hb => ?_⟩
  · rw [hc] at h; cases a <;> cases h
  · rw [hc] at h; cases a <;> cases h
  · rcases borrowish_kind hb with ⟨c, hc⟩ | ⟨c, _, hc, -⟩ <;> · rw [hc] at h; cases a <;> cases h

theorem Rests.weaken (h : Rests cx b i env lent loans ok l v) (hl : lent ⊆ lent') (hs : ok' → ok)
    (henv : ∀ z, cx.inScope b i z = true → env'.get z = env.get z) : Rests cx b i env' lent' loans ok' l v := by
  rcases h with h | h
  · exact .inl h
  refine .inr ?_
  match l, h with
  | some .caller, h => exact h.trans hl
  | some (.held z), h =>
    exact ⟨h.1, fun hz u hu => (h.2 hz u (by rw [← henv z hz]; exact hu)).trans (List.append_subset.mpr
      ⟨List.subset_append_left .., hl.trans (List.subset_append_right ..)⟩)⟩
  | some .slot, h =>
    exact fun hk => (h (hs hk)).trans (List.append_subset.mpr
      ⟨List.subset_append_left .., hl.trans (List.subset_append_right ..)⟩)

/-- The same value where more is lent, and in an environment that agrees on what is in scope. -/
theorem Backing.weaken (h : Backing cx b i env lent loans ok t l v) (hl : lent ⊆ lent') (hs : ok' → ok)
    (henv : ∀ z, cx.inScope b i z = true → env'.get z = env.get z) : Backing cx b i env' lent' loans ok' t l v :=
  ⟨fun c hc => (h.unowned c hc).trans hl, fun hc j hj => hl (h.task hc j hj), fun hb => (h.rests hb).weaken hl hs henv⟩

theorem Rests.trust (h : Rests cx b i env lent loans ok l v) (hk : ok) : Rests cx b i env lent loans True l v :=
  h.imp_right fun h => match l, h with
    | some .caller, h => h
    | some (.held _), h => h
    | some .slot, h => fun _ => h hk

/-! ## What the check says that a value rests on -/

theorem lender_plain {x : VarId} (h : cx.p.lent (cx.varTy x) = false) : cx.lender x = none := by
  simp [Ctx.lender, Ctx.lender.go, h]

theorem lender_param {x : VarId} {d k : Nat} (hs : siteOf cx.ds x = .param d k) (h : cx.p.lent (cx.varTy x) = true) :
    cx.lender x = match (cx.e.blocks[d]?).bind (·.loan x) with
      | some l => some l
      | none => if cx.p.borrowish (cx.varTy x) then some .caller else none := by
  simp only [Ctx.lender, Ctx.lender.go, h, hs, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

theorem lender_held {x z : VarId} {d j : Nat} (hs : siteOf cx.ds x = .stmt d j)
    (h : cx.p.lent (cx.varTy x) = true) (ho : cx.p.owns (cx.varTy z) = true)
    (hst : ((cx.e.blocks[d]?).bind (·.stmts[j]?)).bind Stmt.source = some z) : cx.lender x = some (.held z) := by
  simp only [Ctx.lender, Ctx.lender.go, h, hs, hst, ho, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]

theorem lender_slot {x : VarId} {d j : Nat} (hs : siteOf cx.ds x = .stmt d j)
    (h : cx.p.lent (cx.varTy x) = true) (hst : ((cx.e.blocks[d]?).bind (·.stmts[j]?)).bind Stmt.source = none) :
    cx.lender x = some .slot := by
  simp only [Ctx.lender, Ctx.lender.go, h, hs, hst, Bool.not_true, Bool.false_eq_true, ite_false]

/-- Statement `i` of block `b` is no `swap`. -/
@[expose] def NoSwapAt (cx : Ctx) (b i : Nat) : Prop :=
  ∀ x ty op args new, (cx.e.blocks[b]?).bind (·.stmts[i]?) ≠ some (.swap x ty op args new)

theorem noSwap_succ {lo : Nat} (h : cx.noSwap b lo (i + 1) = true) (hlo : lo ≤ i) :
    cx.noSwap b lo i = true ∧ NoSwapAt cx b i := by
  simp only [Ctx.noSwap, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true] at h ⊢
  refine ⟨h.1, fun x ty op args new e => ?_⟩
  obtain ⟨blk, hb, hs⟩ := Option.bind_eq_some_iff.mp e
  have := h.2
  simp [hb, hs, Nat.not_lt.mpr hlo] at this

/-- A loan from a slot that is good after statement `i` was good before it, and
the statement is no `swap`. -/
theorem fresh_succ {x : VarId} (hx : cx.inScope b i x = true) (hl : cx.lender x = some .slot)
    (h : cx.fresh b (i + 1) (.var x) = true) :
    cx.fresh b i (.var x) = true ∧ NoSwapAt cx b i := by
  simp only [Ctx.fresh, Ctx.slotBorrow, hl, beq_self_eq_true, Bool.not_true, Bool.false_or] at h ⊢
  unfold Ctx.inScope at hx
  cases hs : siteOf cx.ds x with
  | param d k =>
    simp only [hs] at h ⊢
    exact noSwap_succ h (Nat.zero_le _)
  | stmt d j =>
    simp only [hs] at h hx ⊢
    refine noSwap_succ h ?_
    split
    · rename_i e
      exact (show j < i by simpa [beq_iff_eq.mp e] using hx)
    · exact Nat.zero_le _
  | _ => simp [hs] at hx

theorem fresh_of_slot {x : VarId} (h : cx.lender x ≠ some .slot) : cx.fresh b i (.var x) = true := by
  simp [Ctx.fresh, Ctx.slotBorrow, h]

theorem not_stable {x : VarId} (h : cx.lender x = some .slot) : cx.stable (.var x) = false := by
  simp [Ctx.stable, Ctx.slotBorrow, h]

end CoreK
