/-
Calls, returns and the eight edges preserve the invariant.
-/
import CoreK.Proof.Stmt

namespace CoreK
open Std

variable {p : Program}

theorem Env.bind_nil_right (env : Env) (xs : List VarId) : Env.bind env xs [] = env := by
  cases xs <;> rfl

theorem flat_nil (env : Env) : flat env [] = [] := rfl

theorem perm_flat_nil {env : Env} {held : List UInt64} (h : held.Perm (flat env [])) : held = [] :=
  List.perm_nil.mp h

theorem fault_ty_ok (hs : SigmaFacts p) {v : Value} (hv : v.ofKind .fault = true) :
    p.subsetTy (p.findTy .fault) = true → p.hasTy v (p.findTy .fault) = true := by
  intro hsub
  have hk := findTy_kind (subsetTy_ne_noRef hs.types hsub)
  rw [hasTy_base (by rw [hk]; rfl), hk]; exact hv

theorem reason_ty_ok (hs : SigmaFacts p) {v : Value} (hv : v.ofKind .reason = true) :
    p.subsetTy (p.findTy .reason) = true → p.hasTy v (p.findTy .reason) = true := by
  intro hsub
  have hk := findTy_kind (subsetTy_ne_noRef hs.types hsub)
  rw [hasTy_base (by rw [hk]; rfl), hk]; exact hv

theorem Value.ofKind_fault {v : Value} (h : v.ofKind .fault = true) : ∃ n, v = .fault n := by
  cases v <;> simp_all [Value.ofKind]

theorem arm_index {arms : Array Arm} {arm : Arm} (h : arm ∈ arms) : ∃ j, ∃ hj : j < arms.size, arms[j] = arm :=
  Array.mem_iff_getElem.mp h

theorem arm_sites {cx : Ctx} (hsites : validateSites cx = .ok ()) {b : Nat} (hb : b < cx.e.blocks.size)
    {arms : Array Arm} (harms : cx.e.blocks[b].edge.armBinds = arms.map (·.binds))
    {j : Nat} (hj : j < arms.size) :
    ∀ k (hk : k < arms[j].binds.size), siteOf cx.ds arms[j].binds[k] = .arm b j k := by
  intro k hk
  have := (sites_block hsites hb).2.2 j (by rw [harms]; simpa using hj) k (by simp [harms]; exact hk)
  simpa [harms] using this

/-! ## Entering an entry -/

theorem enter_ok (hc : check p = .ok ()) {eid : Nat} (he : eid < p.entries.size) {c : Contract}
    (hcon : p.contractOf (p.entry eid).name = some c) {vs : List Value} (hvs : p.hasTys vs c.inputs.toList = true) :
    FrameOk p (enter p eid vs (pickTokens vs c.take)) := by
  have G := good hc he
  have hc' : (ctxOf p eid).c = c := by
    have := G.entry.contract; rw [hcon] at this; exact (Option.some.inj this).symm
  have hn := G.dom.nonempty
  simp only [ctxOf_e] at hn
  obtain ⟨first, hfirst⟩ : ∃ first, (p.entry eid).blocks[0]? = some first := ⟨_, Array.getElem?_eq_getElem hn⟩
  have hfp := G.entry.firstParams
  have hfh := G.entry.firstHolds
  simp only [hfirst, Option.getD_some, hc'] at hfp hfh
  have hvl : vs.length = first.params.size := by
    have := hasTys_length hvs; rw [← hfp] at this; simpa using this
  have hsize : (Array.replicate (p.entry eid).vars.size (none : Option Value)).size = (ctxOf p eid).ds.size := by
    rw [Array.size_replicate]; exact G.entry.dsSize.symm
  obtain ⟨hbind, hkeep⟩ := bind_params (cx := ctxOf p eid) G.entry.sites G.entry.back hsize (b := 0)
    (by simpa [ctxOf_e] using hfirst) hvl
  have BF := G.blocks 0 hn
  have BFs := BF.scope
  have BFb := BF.body
  simp only [ctxOf_e, hfirst, Option.getD_some] at BFs BFb
  let env0 : Env := Env.bind (Array.replicate (p.entry eid).vars.size none) (first.params.toList.map (·.1)) vs
  have henter : enter p eid vs (pickTokens vs c.take) =
      { entry := eid, block := 0, pc := 0, env := env0, held := pickTokens vs c.take } := by
    simp [enter, hfirst, env0]
  rw [henter]
  refine ⟨he, hn, G.dom.root, Nat.zero_le _, first.contract.holds.toList, by simpa [Frame.blk, hfirst] using BFb, ?_⟩
  refine ⟨?_, ?_, ?_, by simp only [env0, Env.size_bind, Array.size_replicate]; rfl⟩
  · intro x hx
    -- Nothing strictly dominates the first block.
    have hp : ∃ k, siteOf (ctxOf p eid).ds x = .param 0 k := by
      unfold Ctx.inScope at hx
      split at hx
      · rename_i d k hs
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at hx
        rcases hx with rfl | ⟨hne, hanc⟩
        · exact ⟨k, hs⟩
        · exact absurd (Dom.isAnc_zero G.dom.depth0 hanc) hne
      · rename_i d j hs
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
          decide_eq_true_eq] at hx
        rcases hx with ⟨-, hj⟩ | ⟨hne, hanc⟩
        · omega
        · exact absurd (Dom.isAnc_zero G.dom.depth0 hanc) hne
      · simp at hx
    obtain ⟨k, hk⟩ := hp
    have hreal := (back_real G.entry.back (by rw [hk]; simp)).2
    rw [hk] at hreal
    obtain ⟨hb0, hkk, hx'⟩ := hreal
    have hf' : (ctxOf p eid).e.blocks[0] = first := by
      have := Array.getElem?_eq_getElem hb0
      simp only [ctxOf_e] at this
      rw [hfirst] at this; exact (Option.some.inj this).symm
    have hkk' : k < first.params.size := by rw [← hf']; exact hkk
    have hx'' : first.params[k].1 = x := by subst hf'; exact hx'
    subst hx''
    refine ⟨vs[k]'(by omega), hbind k hkk', ?_⟩
    rw [varTy_param hk hb0 hkk]
    have h1 := hasTys_get hvs k (by omega) (by rw [← hfp]; simpa using hkk')
    have h2 : (ctxOf p eid).e.blocks[0].params[k].2 = c.inputs[k]'(by rw [← hfp]; simpa using hkk') := by
      simp only [hf', ← hfp]; simp
    rw [h2]; simpa using h1
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    simpa using BFs k (by simpa using hk)
  · rw [hfh]
    apply List.Perm.of_eq
    symm
    apply flat_pick (by simpa using hvl)
    intro k hk hv
    simpa using hbind k (by simpa using hk)

/-! ## Handing an exit to the caller -/

theorem deliver_ok (hc : check p = .ok ()) {st : State} {rest : List Frame} {callee : Nat} {k : ExitKind}
    {vs : List Value} {given : List UInt64} (hrun : st.status = .run) (hstore : p.storeOk st.store)
    (hcallers : CallersOk p callee rest) {c : Contract}
    (hcon : p.contractOf (p.entry callee).name = some c) {x : ExitSpec} (hx : x ∈ c.exits) (hk : x.kind = k)
    (hpl : ∀ e, vs.length = (exitTys (ctxOf p e) c k).size)
    (hpty : ∀ e j (h1 : j < vs.length) (h2 : j < (exitTys (ctxOf p e) c k).size),
      p.subsetTy (exitTys (ctxOf p e) c k)[j] = true → p.hasTy vs[j] (exitTys (ctxOf p e) c k)[j] = true)
    (hgiven : given = pickTokens vs (exitGive x)) :
    Inv p (deliver p st rest k vs given) := by
  cases rest with
  | nil => simp [deliver, Inv]
  | cons cf rest' =>
    obtain ⟨⟨hfe, hb, hreach, hpc, o, args, loc, arms, S, c', hedge, hcallee, hlt, hcon', harms, hrel⟩, hrest⟩ :=
      hcallers
    rw [hcon] at hcon'; cases hcon'
    obtain ⟨arm, hfind, hchk⟩ := harms x hx
    rw [hk] at hfind
    have G := good hc hfe
    have hblk : cf.blk p = (p.entry cf.entry).blocks[cf.block] := by simp [Frame.blk, hb]
    rw [hblk] at hedge hpc
    obtain ⟨hmem, -⟩ := findArm_mem hfind
    obtain ⟨j, hj, rfl⟩ := arm_index hmem
    have hsite := arm_sites G.entry.sites hb (arms := arms) (by simp [ctxOf_e, hedge, Edge.armBinds]) hj
    have hbl : arms[j].binds.size = (exitTys (ctxOf p cf.entry) c k).size := by
      have := hchk; simp only [checkArm, Except.bind_unit_ok, req_ok, beq_iff_eq] at this
      rw [← hk]; exact this.1
    rw [hpc] at hchk hrel
    rw [hk] at hchk
    have hdssize := env_size_ds G hrel
    obtain ⟨f, hf, hok, he⟩ := takeArm_ok hc hfe hb hreach (j := j)
      (by rw [hedge]; exact Array.mem_map.mpr ⟨arms[j], Array.getElem_mem hj, rfl⟩) hsite hchk (payload := vs) (acquired := given)
      (hpl cf.entry) (hpty cf.entry) hrel.env
      (by rw [hgiven]; exact held_arm G.entry.back hdssize hsite (by rw [hbl]; exact hpl cf.entry) hrel.scope hrel.held _)
      hrel.size
    have : deliver p st (cf :: rest') k vs given = { st with stack := f :: rest' } := by
      simp [deliver, hblk, hedge, hfind, hf]
    rw [this]
    simp only [Inv, hrun]
    exact ⟨hstore, hok, he ▸ hrest⟩

end CoreK
