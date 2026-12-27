/-
Definition sites and scope.
-/
module

public import CoreK.Proof.Facts
import all CoreK.Check

public section

namespace CoreK

variable {p : Program}

/-! ## Definition sites -/

section Sites
variable {cx : Ctx}

theorem sites_block (h : validateSites cx = .ok ()) {b : Nat} (hb : b < cx.e.blocks.size) :
    (∀ k (hk : k < cx.e.blocks[b].params.size), siteOf cx.ds cx.e.blocks[b].params[k].1 = .param b k) ∧
    (∀ i (hi : i < cx.e.blocks[b].stmts.size), siteOf cx.ds cx.e.blocks[b].stmts[i].dst = .stmt b i) ∧
    (∀ j (hj : j < cx.e.blocks[b].edge.armBinds.size) k (hk : k < cx.e.blocks[b].edge.armBinds[j].size),
      siteOf cx.ds cx.e.blocks[b].edge.armBinds[j][k] = .arm b j k) := by
  have := forIdx_ok h b hb
  simp only [Array.getElem?_eq_getElem hb, Option.getD_some, Except.bind_unit_ok] at this
  obtain ⟨h1, h2, h3⟩ := this
  refine ⟨fun k hk => ?_, fun i hi => ?_, fun j hj k hk => ?_⟩
  · have := forIdx_ok h1 k hk
    simpa [Array.getElem?_eq_getElem hk] using this
  · have := forIdx_ok h2 i hi
    simpa [Array.getElem?_eq_getElem hi] using this
  · have := forIdx_ok h3 j hj
    simp only [Array.getElem?_eq_getElem hj, Option.getD_some] at this
    have := forIdx_ok this k hk
    simpa [Array.getElem?_eq_getElem hk] using this

theorem siteOf_some {ds : Array Site} {x : VarId} (h : siteOf ds x ≠ .none) :
    ∃ hx : x.toNat < ds.size, ds[x.toNat] = siteOf ds x := by
  unfold siteOf at *
  cases hd : ds[x.toNat]? with
  | none => simp [hd] at h
  | some s =>
    obtain ⟨hx, e⟩ := Array.getElem?_eq_some_iff.mp hd
    exact ⟨hx, by simp [e]⟩

theorem option_getD_map_true {α : Type} {o : Option α} {f : α → Bool} (h : (o.map f).getD false = true) :
    ∃ a, o = some a ∧ f a = true := by
  cases o <;> simp_all

theorem back_real (h : validateSitesBack cx = .ok ()) {x : VarId} (hx : siteOf cx.ds x ≠ .none) :
    x.toNat < cx.ds.size ∧
    match siteOf cx.ds x with
    | .none => True
    | .param b k => ∃ hb : b < cx.e.blocks.size, ∃ hk : k < cx.e.blocks[b].params.size,
        cx.e.blocks[b].params[k].1 = x
    | .stmt b i => ∃ hb : b < cx.e.blocks.size, ∃ hi : i < cx.e.blocks[b].stmts.size,
        cx.e.blocks[b].stmts[i].dst = x
    | .arm _ _ _ => True := by
  obtain ⟨hlt, hds⟩ := siteOf_some hx
  refine ⟨hlt, ?_⟩
  have := forIdx_ok h x.toNat hlt
  simp only [req_ok, Array.getElem?_eq_getElem hlt, Option.getD_some, hds,
    UInt32.ofNat_toNat] at this
  revert this
  cases siteOf cx.ds x with
  | none => simp
  | arm => simp
  | param b k =>
    intro hr
    obtain ⟨blk, hblk, hk⟩ := option_getD_map_true hr
    obtain ⟨blk', hb', e⟩ := Option.bind_eq_some_iff.mp hblk
    obtain ⟨hb, e1⟩ := Array.getElem?_eq_some_iff.mp hb'
    subst e1
    obtain ⟨hkk, e2⟩ := Array.getElem?_eq_some_iff.mp e
    subst e2
    exact ⟨hb, hkk, by simpa using hk⟩
  | stmt b i =>
    intro hr
    obtain ⟨blk, hblk, hk⟩ := option_getD_map_true hr
    obtain ⟨blk', hb', e⟩ := Option.bind_eq_some_iff.mp hblk
    obtain ⟨hb, e1⟩ := Array.getElem?_eq_some_iff.mp hb'
    subst e1
    obtain ⟨hii, e2⟩ := Array.getElem?_eq_some_iff.mp e
    subst e2
    exact ⟨hb, hii, by simpa using hk⟩

end Sites

/-! ## Scope -/

section Scope
variable {cx : Ctx}

theorem inScope_mono {b i : Nat} {x : VarId} (h : cx.inScope b i x = true) : cx.inScope b (i + 1) x = true := by
  unfold Ctx.inScope at *
  cases hs : siteOf cx.ds x with
  | none => rw [hs] at h; simp at h
  | arm => rw [hs] at h; simp at h
  | param => rw [hs] at h; exact h
  | stmt d j =>
    rw [hs] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
    rcases h with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr h

theorem inScope_succ {b i : Nat} {x : VarId} (h : cx.inScope b (i + 1) x = true) :
    cx.inScope b i x = true ∨ siteOf cx.ds x = .stmt b i := by
  unfold Ctx.inScope at *
  split at h
  · simp_all
  · rename_i d j hs
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    rcases h with ⟨rfl, hj⟩ | h
    · by_cases hji : j < i
      · left; simp [hji]
      · right
        have : j = i := by omega
        subst this
        first | exact hs | rfl
    · left; simp [Ctx.carries, h.1, Array.contains_iff_mem.mp h.2]
  · simp at h

theorem not_inScope_stmt {b i : Nat} {x : VarId} (h : siteOf cx.ds x = .stmt b i) :
    cx.inScope b i x = false := by
  simp [Ctx.inScope, h]

theorem inScope_stmt {b i : Nat} {x : VarId} (h : siteOf cx.ds x = .stmt b i) :
    cx.inScope b (i + 1) x = true := by
  simp [Ctx.inScope, h]

theorem inScope_param {b i k : Nat} {x : VarId} (h : siteOf cx.ds x = .param b k) :
    cx.inScope b i x = true := by
  simp [Ctx.inScope, h]

theorem not_inScope_arm {b i bb j k : Nat} {x : VarId} (h : siteOf cx.ds x = .arm bb j k) :
    cx.inScope b i x = false := by
  simp [Ctx.inScope, h]

/-- A variable in scope on arrival at block `t` that is not one of its
parameters is one that `t` carries over. -/
theorem carried {t : Nat} {tb : Block} (htb : cx.e.blocks[t]? = some tb) {x : VarId}
    (hx : cx.inScope t 0 x = true) (hnp : ∀ k, siteOf cx.ds x ≠ .param t k) :
    tb.contract.uses.contains x = true := by
  unfold Ctx.inScope Ctx.carries Ctx.uses at hx
  rw [htb] at hx
  split at hx
  · rename_i d k hs
    simp only [Option.map_some, Option.getD_some, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne,
      ne_eq] at hx
    rcases hx with rfl | ⟨-, h⟩
    · exact absurd hs (hnp k)
    · exact h
  · simp only [Option.map_some, Option.getD_some, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
      decide_eq_true_eq, bne_iff_ne, ne_eq] at hx
    rcases hx with ⟨-, hj⟩ | ⟨-, h⟩
    · omega
    · exact h
  · simp at hx

end Scope

end CoreK
