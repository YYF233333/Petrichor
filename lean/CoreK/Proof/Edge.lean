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
    p.subsetTy (p.findTy .fault) = true → p.Fits v (p.findTy .fault) := by
  intro hsub
  have hk := findTy_kind (subsetTy_ne_noRef hs.types hsub)
  exact hasTy_ofKind (by rw [hk]; exact hv)

theorem reason_ty_ok (hs : SigmaFacts p) {v : Value} (hv : v.ofKind .reason = true) :
    p.subsetTy (p.findTy .reason) = true → p.Fits v (p.findTy .reason) := by
  intro hsub
  have hk := findTy_kind (subsetTy_ne_noRef hs.types hsub)
  exact hasTy_ofKind (by rw [hk]; exact hv)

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

/-- Distinct parameter names bound the number of parameters, so converting a
parameter position to UInt32 cannot wrap. -/
theorem params_size {ds : Array Site} {b : Nat} {ps : Array (VarId × TyId)}
    (hsite : ∀ k (hk : k < ps.size), siteOf ds ps[k].1 = .param b k) :
    ps.size ≤ 2 ^ 32 := by
  have hn : (ps.toList.map (fun pr => pr.1.toNat)).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij he
    simp only [List.getElem_map, Array.getElem_toList] at he
    have h := hsite i (by simpa using hi)
    rw [UInt32.toNat_inj.mp he, hsite j (by simpa using hj)] at h
    exact Nat.ne_of_lt hij (Site.param.inj h).2.symm
  have hs : ps.toList.map (fun pr => pr.1.toNat) ⊆ List.range (2 ^ 32) := by
    intro i hi
    obtain ⟨pr, _, rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (UInt32.toNat_lt _)
  simpa only [List.length_map, Array.length_toList, List.length_range] using hn.length_le_of_subset hs

theorem pickVars_ownPos (p : Program) (ps : Array (VarId × TyId)) (hsize : ps.size ≤ 2 ^ 32) :
    pickVars (ps.map (·.1)) (p.ownPos (ps.map (·.2))) =
      (ps.toList.filter (p.owns ·.2)).map (·.1) := by
  let get := fun i : Nat => ps[i]?.getD default
  have hall : (List.range ps.size).map get = ps.toList := by
    apply List.ext_getElem
    · simp
    · intro i _ hi
      simp [get, Array.getElem?_eq_getElem (show i < ps.size by simpa using hi)]
  simp only [pickVars, Program.ownPos, Array.toList_map, Array.size_map]
  rw [← hall]
  have hks : ∀ i ∈ List.range ps.size, i < ps.size := fun _ => List.mem_range.mp
  generalize List.range ps.size = ks at hks ⊢
  induction ks with
  | nil => rfl
  | cons i is ih =>
    have hi := hks i (List.mem_cons_self ..)
    have he : (UInt32.ofNat i).toNat = i := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hsize)]
    have tail := ih (fun j hj => hks j (List.mem_cons_of_mem _ hj))
    simp only [List.filter_cons, List.map_cons, Array.getElem?_map, get, Array.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some] at tail ⊢
    split <;> simp only [List.map_cons, List.filterMap_cons, he,
      Array.getElem?_eq_getElem hi, Option.map_some, tail]

theorem enter_ok {store : Store} (hc : check p = .ok ()) {eid : Nat} (he : eid < p.entries.size) {c : Contract}
    (hcon : p.contractOf (p.entry eid).name = some c) {vs : List Value} (hvs : p.FitsList vs c.inputs.toList) :
    FrameOk p store (enter p eid vs (pickTokens vs (p.ownPos c.inputs))) := by
  have G := good hc he
  have hc' : (ctxOf p eid).c = c := by
    have := G.entry.contract; rw [hcon] at this; exact (Option.some.inj this).symm
  have hn := G.entry.nonempty
  obtain ⟨first, hfirst⟩ : ∃ first, (p.entry eid).blocks[0]? = some first := ⟨_, Array.getElem?_eq_getElem hn⟩
  have hfp := G.entry.firstParams
  simp only [hfirst, Option.getD_some, hc'] at hfp
  have hvl : vs.length = first.params.size := by
    have := hvs.1; rw [← hfp] at this; simpa using this
  have hsize : (Array.replicate (p.entry eid).vars.size (none : Option Value)).size = (ctxOf p eid).ds.size := by
    rw [Array.size_replicate]; exact G.entry.dsSize.symm
  obtain ⟨hbind, hkeep⟩ := bind_params (cx := ctxOf p eid) G.entry.sites G.entry.back hsize (b := 0)
    (by simpa [ctxOf_e] using hfirst) hvl
  have BF := G.blocks 0 hn
  have BFs := BF.scope
  have BFb := BF.body
  have h0 := BF.first rfl
  simp only [ctxOf_e, hfirst, Option.getD_some] at BFs BFb h0
  let env0 : Env := Env.bind (Array.replicate (p.entry eid).vars.size none) (first.params.toList.map (·.1)) vs
  have henter : enter p eid vs (pickTokens vs (p.ownPos c.inputs)) =
      { entry := eid, block := 0, pc := 0, env := env0, held := pickTokens vs (p.ownPos c.inputs) } := by
    simp [enter, hfirst, env0]
  rw [henter]
  refine ⟨he, hn, Nat.zero_le _, (ctxOf p eid).blockHolds first, by simpa [Frame.blk, hfirst] using BFb, ?_⟩
  refine ⟨?_, ?_, ?_, by simp only [env0, Env.size_bind, Array.size_replicate]; rfl,
    by simp [BF.firstFacts rfl], fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · intro x hx
    -- The first block carries nothing over.
    have hp : ∃ k, siteOf (ctxOf p eid).ds x = .param 0 k := by
      refine Classical.byContradiction fun hnp => ?_
      have hu := carried (cx := ctxOf p eid) (by simpa [ctxOf_e] using hfirst) hx
        (fun k e => hnp ⟨k, e⟩)
      simp [h0] at hu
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
    have h1 := hvs.2 k (by omega) (by rw [← hfp]; simpa using hkk')
    have h2 : (ctxOf p eid).e.blocks[0].params[k].2 = c.inputs[k]'(by rw [← hfp]; simpa using hkk') := by
      simp only [hf', ← hfp]; simp
    rw [h2]; simpa using h1
  · exact BFs
  · have hsites := (sites_block G.entry.sites hn).1
    have hfirst' : (p.entry eid).blocks[0] = first := (Array.getElem?_eq_some_iff.mp hfirst).2
    simp only [ctxOf_e, hfirst'] at hsites
    simp only [Ctx.blockHolds, ctxOf_p, h0, Array.toList_empty, List.filter_nil, List.append_nil]
    rw [← pickVars_ownPos p first.params (params_size hsites), hfp]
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
    (hneed : (k != .stop || (p.entry callee).mayStop) = true)
    (hpl : ∀ e, vs.length = (exitTys (ctxOf p e) c k).size)
    (hpty : ∀ e j (h1 : j < vs.length) (h2 : j < (exitTys (ctxOf p e) c k).size),
      p.subsetTy (exitTys (ctxOf p e) c k)[j] = true → p.Fits vs[j] (exitTys (ctxOf p e) c k)[j])
    (hgiven : ∀ e, given = pickTokens vs (exitGive (ctxOf p e) c k))
    {handed : List UInt64} (hhand : c.final = false → handed = []) :
    Inv p (deliver p st rest k vs given handed) := by
  cases rest with
  | nil => simp [deliver, Inv]
  | cons cf rest' =>
    obtain ⟨⟨hfe, hb, hpc, o, args, loc, arms, S, c', hedge, hcallee, hlt, hcon', hfin, harms, _, hrel⟩, hrest⟩ :=
      hcallers
    rw [hcon] at hcon'; cases hcon'
    have hh := hhand hfin
    subst hh
    obtain ⟨arm, hfind, hchk⟩ := harms x (Array.mem_filter.mpr ⟨hx, by rw [hk]; exact hneed⟩)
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
    obtain ⟨f, hf, hok, he⟩ := takeArm_ok hc hfe hb (j := j) hsite hchk (payload := vs) (acquired := given)
      (hpl cf.entry) (hpty cf.entry) hrel.env
      (by rw [hgiven cf.entry]; exact held_arm G.entry.back hdssize hsite (by rw [hbl]; exact hpl cf.entry) hrel.scope hrel.held _)
      hrel.size (kept_ready G hb hrel.facts st.store)
    have : deliver p st (cf :: rest') k vs given [] = { st with stack := f :: rest' } := by
      simp [deliver, hblk, hedge, hfind, hf]
    rw [this]
    simp only [Inv, hrun]
    exact ⟨hstore, hok, he ▸ hrest⟩

end CoreK
