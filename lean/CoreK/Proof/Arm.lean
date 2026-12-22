/-
Entering a block along an edge, and taking an arm.
-/
import CoreK.Proof.Frame

namespace CoreK

variable {p : Program} {ec : ExecCtx}

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem varTy_param {cx : Ctx} {x : VarId} {b k : Nat} (hs : siteOf cx.ds x = .param b k)
    (hb : b < cx.e.blocks.size) (hk : k < cx.e.blocks[b].params.size) :
    cx.varTy x = cx.e.blocks[b].params[k].2 := by
  simp [Ctx.varTy, hs, varTyAt, Array.getElem?_eq_getElem hb, Array.getElem?_eq_getElem hk]

theorem varTy_stmt {cx : Ctx} {x : VarId} {b i : Nat} (hs : siteOf cx.ds x = .stmt b i)
    (hb : b < cx.e.blocks.size) (hi : i < cx.e.blocks[b].stmts.size) :
    cx.varTy x = cx.e.blocks[b].stmts[i].ty := by
  simp [Ctx.varTy, hs, varTyAt, Array.getElem?_eq_getElem hb, Array.getElem?_eq_getElem hi]

/-- Binding the parameters of block `b` of entry `cx.e`. -/
theorem bind_params {cx : Ctx} (hsites : validateSites cx = .ok ()) (hback : validateSitesBack cx = .ok ())
    {env : Env} (hsize : env.size = cx.ds.size) {b : Nat} {blk : Block} (hblk : cx.e.blocks[b]? = some blk)
    {vs : List Value} (hl : vs.length = blk.params.size) :
    (∀ k (hk : k < blk.params.size),
      (Env.bind env (blk.params.toList.map (·.1)) vs).get blk.params[k].1 = some (vs[k]'(by omega))) ∧
    (∀ y, (∀ k, siteOf cx.ds y ≠ .param b k) →
      (Env.bind env (blk.params.toList.map (·.1)) vs).get y = env.get y) := by
  obtain ⟨hb, rfl⟩ := Array.getElem?_eq_some_iff.mp hblk
  have hs := (sites_block hsites hb).1
  constructor
  · intro k hk
    apply env_get_bind_some (k := k) (by simpa using hk) (by omega) (by simp)
    · intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨pr, hpr, rfl⟩ := hy
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hpr
      have := hs j (by simpa using hj)
      rw [hsize]
      apply site_lt hback
      simp only [Array.getElem_toList] at this ⊢
      rw [this]; simp
    · intro j hj e
      simp only [List.getElem_map, Array.getElem_toList] at e
      have h1 := hs j (by simpa using hj)
      have h2 := hs k hk
      rw [e, h2] at h1
      simp at h1; exact h1.symm
  · intro y hy
    apply Env.get_bind_not_mem
    intro hm
    simp only [List.mem_map] at hm
    obtain ⟨pr, hpr, rfl⟩ := hm
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hpr
    have := hs j (by simpa using hj)
    simp only [Array.getElem_toList] at e
    rw [e] at this
    exact hy j this

/-- Parameters are bound in parallel. Substitution therefore gives the value
on arrival for both a direct argument and each locator of a read. -/
theorem fact_subst {store : Store} {env env' : Env} {params : Array (VarId × TyId)} {args : Array Atom} {f : Fact}
    (h : (substFact params args f).Holds p store env)
    (hsub : ∀ y, evalAtom env (substParam params args y) = env'.get y) : f.Holds p store env' := by
  have e : ∀ a ∈ f.args.toList, CArg.value p store env' a = CArg.value p store env (substArg params args a) := by
    intro a _
    cases a with
    | var y => rw [substArg, CArg.value_ofAtom, hsub]; rfl
    | read s ts ls =>
      simp only [substArg, CArg.value, Array.toList_map, evalAtoms_mapM, List.mapM_map]
      congr 1
      apply mapM_congr
      rintro (y | l) _
      · exact (hsub y).symm
      · rfl
    | _ => rfl
  simp only [Fact.Holds, Fact.test, substFact, Array.toList_map, List.mapM_map] at h ⊢
  rw [mapM_congr e]
  exact h

theorem goto_ok (hc : check p = .ok ()) {store : Store} {fr : Frame}
    (hfe : fr.entry < p.entries.size) (hb : fr.block < (p.entry fr.entry).blocks.size)
    {arm : ArmCtx} {S : List VarId} {known : List Fact} {t : Target}
    (hchk : checkTarget (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size arm S known t
      = .ok ())
    (hfacts : ∀ f ∈ known, f.Holds p store fr.env)
    (henv : EnvOk p (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size fr.env)
    (harm : ArmOk p arm fr.env)
    (haccept : ec ∈ (ctxOf p fr.entry).c.ctxs) (hctx : fr.env.InCtx ec)
    (hheld : fr.held.Perm (flat fr.env S))
    (hsize : fr.env.size = (p.entry fr.entry).vars.size) :
    ∃ fr', goto p fr t = .ok fr' ∧ FrameOk p ec store fr' ∧ fr'.entry = fr.entry ∧ fr'.held = fr.held := by
  have G := good hc hfe
  obtain ⟨tb, htb⟩ : ∃ tb, (p.entry fr.entry).blocks[t.block.toNat]? = some tb := by
    simp only [checkTarget, ctxOf_e] at hchk
    split at hchk
    · rename_i tb h; exact ⟨tb, h⟩
    · simp [fail] at hchk
  have htn : t.block.toNat < (p.entry fr.entry).blocks.size := (Array.getElem?_eq_some_iff.mp htb).1
  have BF := G.blocks t.block.toNat htn
  have BFs := BF.scope
  have BFp := BF.params
  have BFb := BF.body
  simp only [ctxOf_e, htb, Option.getD_some, ctxOf_p] at BFs BFp BFb
  simp only [checkTarget, ctxOf_e, htb, Except.bind_unit_ok, req_ok, beq_iff_eq] at hchk
  obtain ⟨hlen, hargs, huses, hholds, hfk⟩ := hchk
  -- The arguments evaluate to values that fit the parameters.
  obtain ⟨vs, hvs, hty⟩ := atoms_eval (ctxOf_p p fr.entry) henv harm (as := t.args) (ts := tb.params.map (·.2))
    (by simpa using hlen) (fun j hj => by simpa using BFp j (by simpa using hj))
    (fun j hj => by
      have := forIdx_ok hargs j hj
      simp only [Except.bind_unit_ok, req_ok] at this
      simpa [Array.getElem?_map] using this.1)
  have hvl : vs.length = tb.params.size := by simpa using hty.1
  have hdssize : fr.env.size = (ctxOf p fr.entry).ds.size := by rw [hsize, G.entry.dsSize]
  obtain ⟨hbind, hkeep⟩ := bind_params (cx := ctxOf p fr.entry) G.entry.sites G.entry.back hdssize
    (b := t.block.toNat) (by simpa [ctxOf_e] using htb) hvl
  -- What an atom of the edge reads before the jump, its parameter reads after.
  have hsub : ∀ y, evalAtom fr.env (substParam tb.params t.args y) =
      (Env.bind fr.env (tb.params.toList.map (·.1)) vs).get y := by
    intro y
    unfold substParam
    split
    · rename_i k hk
      obtain ⟨hkp, hky, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hk
      have hky' : tb.params[k].1 = y := by simpa using hky
      have hka : k < t.args.size := by omega
      obtain ⟨-, hg⟩ := evalAtoms_spec hvs
      have := hg k (by simpa using hka) (by omega)
      simp only [Array.getElem_toList] at this
      rw [Array.getElem?_eq_getElem hka, Option.getD_some, this, ← hky', hbind k hkp]
    · rename_i hn
      have hnot : ∀ k, siteOf (ctxOf p fr.entry).ds y ≠ .param t.block.toNat k := by
        intro k hk
        have hreal := (back_real G.entry.back (by rw [hk]; simp)).2
        rw [hk] at hreal
        obtain ⟨hb', hkk, hx'⟩ := hreal
        have htb' : (ctxOf p fr.entry).e.blocks[t.block.toNat] = tb := by
          have := Array.getElem?_eq_getElem hb'
          simp only [ctxOf_e] at this
          rw [htb] at this; exact (Option.some.inj this).symm
        have hkk' : k < tb.params.size := by rw [← htb']; exact hkk
        have := (Array.findIdx?_eq_none_iff.mp hn) tb.params[k] (Array.getElem_mem hkk')
        have hx'' : tb.params[k].1 = y := by subst htb'; exact hx'
        simp [hx''] at this
      simp [evalAtom, hkeep y hnot]
  refine ⟨{ fr with block := t.block.toNat, pc := 0, env := Env.bind fr.env (tb.params.toList.map (·.1)) vs },
    by simp [goto, htb, hvs], ?_, rfl, rfl⟩
  refine ⟨hfe, htn, Nat.zero_le _, (ctxOf p fr.entry).blockHolds tb, ?_, ?_⟩
  · simpa [Frame.blk, htb] using BFb
  refine ⟨?_, ?_, ?_, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
    haccept, hctx.bind _ (hctx.eval hvs)⟩
  · -- Every variable in scope on arrival has a value with the required shape.
    intro x hx
    by_cases hp : ∃ k, siteOf (ctxOf p fr.entry).ds x = .param t.block.toNat k
    · obtain ⟨k, hk⟩ := hp
      have hreal := (back_real G.entry.back (by rw [hk]; simp)).2
      rw [hk] at hreal
      obtain ⟨hb', hkk, hx'⟩ := hreal
      have htb' : (ctxOf p fr.entry).e.blocks[t.block.toNat] = tb := by
        have := Array.getElem?_eq_getElem hb'
        simp only [ctxOf_e] at this
        rw [htb] at this; exact (Option.some.inj this).symm
      have hkk' : k < tb.params.size := by rw [← htb']; exact hkk
      have hx'' : tb.params[k].1 = x := by subst htb'; exact hx'
      subst hx''
      refine ⟨vs[k]'(by omega), hbind k hkk', ?_⟩
      rw [varTy_param hk hb' hkk]
      have := hty.2 k (by omega) (by simpa using hkk')
      simp only [htb']
      simpa using this
    · have hnp : ∀ k, siteOf (ctxOf p fr.entry).ds x ≠ .param t.block.toNat k := fun k e => hp ⟨k, e⟩
      have hu := carried (cx := ctxOf p fr.entry) (by simpa [ctxOf_e] using htb) hx hnp
      obtain ⟨j, hj, hjx⟩ := Array.mem_iff_getElem.mp (Array.contains_iff_mem.mp hu)
      have hin := forIdx_ok huses j hj
      simp only [Array.getElem?_eq_getElem hj, Option.getD_some, hjx, Except.bind_unit_ok, req_ok] at hin
      obtain ⟨v, hv, hvt⟩ := henv x hin.1
      exact ⟨v, by rw [hkeep x hnp]; exact hv, hvt⟩
  · exact BFs
  · -- The edge supplies the target's owning parameters and carried variables.
    have hperm := List.isPerm_iff.mp hholds
    refine hheld.trans ?_
    have e1 : flat fr.env S = (S.map Atom.var).flatMap (fun a => ((evalAtom fr.env a).map Value.tokens).getD []) := by
      simp [flat, List.flatMap_map, evalAtom]
    rw [e1]
    refine (List.Perm.flatMap_right _ hperm).trans (List.Perm.of_eq ?_)
    rw [List.flatMap_map]
    simp only [flat]
    apply flatMap_congr'
    intro y _
    rw [hsub y]
  · rw [Env.size_bind, hsize]; rfl
  · -- The target's facts: the edge knew each of them, read through its arguments.
    intro f hf
    rw [Ctx.facts_eq, ctxOf_e, htb, Option.getD_some] at hf
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
    have hk' : k < tb.contract.facts.size := by simpa using hk
    have := forIdx_ok hfk k hk'
    simp only [Array.getElem?_eq_getElem hk', Option.getD_some, req_ok] at this
    exact fact_subst (Fact.knownIn_holds this hfacts) hsub

/-- Binding the payload names of an arm, which are defined only there. -/
theorem bind_binds {cx : Ctx} (hback : validateSitesBack cx = .ok ()) {env : Env}
    (hsize : env.size = cx.ds.size) {b j : Nat} {binds : Array VarId}
    (hsite : ∀ k (hk : k < binds.size), siteOf cx.ds binds[k] = .arm b j k)
    {payload : List Value} (hl : payload.length = binds.size) :
    (∀ k (hk : k < binds.size), (Env.bind env binds.toList payload).get binds[k] = some (payload[k]'(by omega))) ∧
    (∀ y, (∀ bb jj kk, siteOf cx.ds y ≠ .arm bb jj kk) → (Env.bind env binds.toList payload).get y = env.get y) := by
  constructor
  · intro k hk
    have := env_get_bind_some (env := env) (xs := binds.toList) (vs := payload) (x := binds[k]) (k := k)
      (by simpa using hk) (by omega) (by simp)
      (by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
        rw [hsize]; apply site_lt hback
        simp only [Array.getElem_toList]
        rw [hsite i (by simpa using hi)]; simp)
      (by
        intro i hi e
        simp only [Array.getElem_toList] at e
        have h1 := hsite i (by simpa using hi)
        rw [e, hsite k hk] at h1
        simp at h1; exact h1.symm)
    exact this
  · intro y hy
    apply Env.get_bind_not_mem
    intro hm
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hm
    simp only [Array.getElem_toList] at e
    have := hsite i (by simpa using hi)
    rw [e] at this
    exact hy _ _ _ this

theorem not_arm_of_scope {cx : Ctx} {b i : Nat} {y : VarId} (h : cx.inScope b i y = true) :
    ∀ bb jj kk, siteOf cx.ds y ≠ .arm bb jj kk := by
  intro bb jj kk e
  rw [not_inScope_arm e] at h
  cases h

/-- The common case of an arm's holdings: the state before the action plus
what the arm acquires at positions `give`. -/
theorem held_arm {cx : Ctx} (hback : validateSitesBack cx = .ok ()) {fr : Frame}
    (hsize : fr.env.size = cx.ds.size) {b n j : Nat} {binds : Array VarId}
    (hsite : ∀ k (hk : k < binds.size), siteOf cx.ds binds[k] = .arm b j k)
    {payload : List Value} (hl : payload.length = binds.size) {S : List VarId}
    (hS : ∀ y ∈ S, cx.inScope b n y = true) (hheld : fr.held.Perm (flat fr.env S)) (give : Array UInt32) :
    (fr.held ++ pickTokens payload give).Perm
      (flat (Env.bind fr.env binds.toList payload) (S ++ pickVars binds give)) := by
  obtain ⟨hget, hkeep⟩ := bind_binds hback hsize hsite hl
  rw [flat_append, flat_congr (fun y hy => hkeep y (not_arm_of_scope (hS y hy))),
    flat_pick hl (fun k hk _ => hget k hk) give]
  exact hheld.append_right _

theorem takeArm_ok (hc : check p = .ok ()) {store : Store} {fr : Frame}
    (hfe : fr.entry < p.entries.size) (hb : fr.block < (p.entry fr.entry).blocks.size)
    {S : List VarId} {known : List Fact} {tys : Array TyId} {give : Array UInt32} {arm : Arm} {j : Nat}
    (hsite : ∀ k (hk : k < arm.binds.size), siteOf (ctxOf p fr.entry).ds arm.binds[k] = .arm fr.block j k)
    (hchk : checkArm (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size S known tys give arm
      = .ok ())
    {payload : List Value} {acquired : List UInt64}
    (hpl : payload.length = tys.size)
    (hpty : ∀ k (h1 : k < payload.length) (h2 : k < tys.size), p.subsetTy tys[k] = true →
      p.Fits payload[k] tys[k])
    (haccept : ec ∈ (ctxOf p fr.entry).c.ctxs) (hctx : fr.env.InCtx ec)
    (hpayload : payload.all (·.inCtx ec) = true)
    (henv : EnvOk p (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size fr.env)
    (hheld : (fr.held ++ acquired).Perm (flat (Env.bind fr.env arm.binds.toList payload) (S ++ pickVars arm.binds give)))
    (hsize : fr.env.size = (p.entry fr.entry).vars.size)
    (hfacts : ArmFacts p fr.entry store fr.env known) :
    ∃ fr', takeArm p fr arm payload acquired = .ok fr' ∧ FrameOk p ec store fr' ∧ fr'.entry = fr.entry := by
  have G := good hc hfe
  simp only [checkArm, Except.bind_unit_ok, req_ok, beq_iff_eq] at hchk
  obtain ⟨hbl, hchk⟩ := hchk
  have hdssize : fr.env.size = (ctxOf p fr.entry).ds.size := by rw [hsize, G.entry.dsSize]
  obtain ⟨hget, hkeep⟩ := bind_binds G.entry.back hdssize hsite (payload := payload) (by omega)
  let fr1 : Frame := { fr with env := Env.bind fr.env arm.binds.toList payload, held := fr.held ++ acquired }
  obtain ⟨fr', hg, hok, he, -⟩ := goto_ok hc (fr := fr1) hfe hb hchk
    (fun f hf => Fact.holds_congr (hfacts f hf).1 fun y hy => hkeep y ((hfacts f hf).2 y hy))
    (fun x hx => by
      obtain ⟨v, hv, hvt⟩ := henv x hx
      exact ⟨v, by rw [hkeep x (not_arm_of_scope hx)]; exact hv, hvt⟩)
    (fun k hk => by
      have hk1 : k < arm.binds.size := by simp at hk; omega
      have hk2 : k < tys.size := by simp at hk; omega
      refine ⟨payload[k]'(by omega), ?_, ?_⟩
      · simp only [Array.getElem_zip]; exact hget k hk1
      · simp only [Array.getElem_zip]; exact hpty k (by omega) hk2)
    haccept (hctx.bind _ hpayload) hheld (by rw [Env.size_bind]; exact hsize)
  exact ⟨fr', hg, hok, he⟩

/-- A block's facts, ready for `takeArm_ok`: they hold, and name no arm's payload. -/
theorem facts_ready {eid : Nat} (G : Good p eid) {b : Nat} (hb : b < (p.entry eid).blocks.size)
    {store : Store} {env : Env} (hf : ∀ f ∈ ((ctxOf p eid).facts b).toList, f.Holds p store env) :
    ArmFacts p eid store env ((ctxOf p eid).facts b).toList :=
  fun f hm => ⟨hf f hm, fun y hy => not_arm_of_scope (((G.blocks b hb).factScope f hm).scope y hy)⟩

/-- A host reply or a callee may change any slot. The checker keeps only
facts whose evaluation does not inspect the store. -/
theorem kept_ready {eid : Nat} (G : Good p eid) {b : Nat} (hb : b < (p.entry eid).blocks.size)
    {store : Store} {env : Env} (hf : ∀ f ∈ ((ctxOf p eid).facts b).toList, f.Holds p store env) (store' : Store) :
    ArmFacts p eid store' env ((ctxOf p eid).kept b) := by
  intro f hm
  obtain ⟨hm, hn⟩ := List.mem_filter.mp hm
  obtain ⟨h, hs⟩ := facts_ready G hb hf f hm
  refine ⟨(Fact.test_congr (fun _ _ => rfl) ?_).trans h, hs⟩
  intro s ts ls hr
  have : f.reads = true := Array.any_eq_true'.mpr ⟨_, Array.mem_def.mpr hr, rfl⟩
  simp [this] at hn

end CoreK
