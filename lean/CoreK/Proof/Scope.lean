/-
Definition sites, the dominator certificate and scope.
-/
import CoreK.Proof.Facts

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

/-! ## Dominator certificate -/

def Dom.reached (d : Dom) (b : Nat) : Prop := d.reach[b]?.getD false = true

structure DomFacts (cx : Ctx) : Prop where
  nonempty : 0 < cx.e.blocks.size
  root : cx.dom.reached 0
  depth0 : cx.dom.depthOf 0 = 0
  tree : ∀ b, b < cx.e.blocks.size → b ≠ 0 → cx.dom.reached b →
    ∃ m, cx.dom.idomOf b = some m ∧ m < cx.e.blocks.size ∧ cx.dom.depthOf b = cx.dom.depthOf m + 1
  edge : ∀ src (hs : src < cx.e.blocks.size), cx.dom.reached src →
    ∀ t ∈ cx.e.blocks[src].edge.targets, t.block.toNat < cx.e.blocks.size ∧ cx.dom.reached t.block.toNat ∧
      (t.block.toNat = 0 ∨ ∃ m, cx.dom.idomOf t.block.toNat = some m ∧ cx.dom.isAnc m src = true)

theorem dom_facts {cx : Ctx} (h : validateDom cx = .ok ()) : DomFacts cx := by
  simp only [validateDom, Except.bind_unit_ok, req_ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hn, hr⟩, hd⟩, ht, he⟩ := h
  refine ⟨by simpa using hn, hr, hd, fun b hb hb0 hrb => ?_, fun src hs hrs t ht' => ?_⟩
  · have := forIdx_ok ht b hb
    simp only [Dom.reached] at hrb
    have hcond : ((b != 0) = true ∧ cx.dom.reach[b]?.getD false = true) := ⟨by simpa using hb0, hrb⟩
    simp only [hcond, and_self, ite_true] at this
    split at this
    · rename_i m hm
      simp only [req_ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      exact ⟨m, hm, this.1, this.2⟩
    · simp at this
  · have := forIdx_ok he src hs
    simp only [Dom.reached] at hrs
    simp only [hrs, ite_true, Array.getElem?_eq_getElem hs, Option.map_some, Option.getD_some] at this
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp ht'
    have := forIdx_ok this k hk
    simp only [Array.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, req_ok,
      Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    refine ⟨h1, h2, ?_⟩
    rcases h3 with h3 | h3
    · exact Or.inl h3
    · right
      split at h3
      · rename_i m hm; exact ⟨m, hm, h3⟩
      · simp at h3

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
    · left; simp [h]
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

/-- A variable in scope on arrival at `tgt` that is not a parameter of `tgt` is
in scope at the end of any reachable `src` with an edge to `tgt`. -/
theorem scope_transfer (hd : DomFacts cx) (hback : validateSitesBack cx = .ok ())
    {src : Nat} (hs : src < cx.e.blocks.size) (hrs : cx.dom.reached src)
    {t : Target} (ht : t ∈ cx.e.blocks[src].edge.targets)
    {x : VarId} (hx : cx.inScope t.block.toNat 0 x = true)
    (hnp : ∀ k, siteOf cx.ds x ≠ .param t.block.toNat k) :
    cx.inScope src cx.e.blocks[src].stmts.size x = true := by
  obtain ⟨htn, hrt, hidom⟩ := hd.edge src hs hrs t ht
  -- The definition site strictly dominates the target.
  have key : ∀ d, d ≠ t.block.toNat → cx.dom.isAnc d t.block.toNat = true → cx.dom.isAnc d src = true := by
    intro d hne hanc
    rcases hidom with h0 | ⟨m, hm, hms⟩
    · rw [h0] at hne hanc
      exact absurd (Dom.isAnc_zero hd.depth0 hanc) hne
    · have h0 : t.block.toNat ≠ 0 := by
        intro h0; rw [h0] at hne hanc; exact absurd (Dom.isAnc_zero hd.depth0 hanc) hne
      obtain ⟨m', hm', -, hdep⟩ := hd.tree _ htn h0 hrt
      rw [hm] at hm'; cases hm'
      exact Dom.isAnc_trans (Dom.isAnc_idom hm hdep hanc hne) hms
  unfold Ctx.inScope at hx ⊢
  cases hsite : siteOf cx.ds x with
  | none => rw [hsite] at hx; simp at hx
  | arm => rw [hsite] at hx; simp at hx
  | param d k =>
    rw [hsite] at hx
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at hx ⊢
    rcases hx with rfl | ⟨hne, hanc⟩
    · exact absurd hsite (hnp k)
    · have := key d hne hanc
      by_cases hds : d = src
      · exact Or.inl hds
      · exact Or.inr ⟨hds, this⟩
  | stmt d j =>
    rw [hsite] at hx
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at hx ⊢
    rcases hx with ⟨-, hj0⟩ | ⟨hne, hanc⟩
    · omega
    · have hsrc := key d hne hanc
      by_cases hds : d = src
      · left
        subst hds
        have hreal := (back_real hback (by rw [hsite]; simp)).2
        rw [hsite] at hreal
        obtain ⟨_, hj, _⟩ := hreal
        exact ⟨rfl, hj⟩
      · exact Or.inr ⟨hds, hsrc⟩

end Scope

end CoreK
