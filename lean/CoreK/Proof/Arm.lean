/-
Entering a block along an edge, and taking an arm.
-/
module

public import CoreK.Proof.Frame
import all CoreK.Prims
import all CoreK.Check
import all CoreK.Semantics

public section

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

theorem quiet_iff {cx : Ctx} {b n : Nat} {x : VarId} (h : cx.slotReaches b n x = true) :
    cx.quietEdge b = true ∧ ((∃ d j k, siteOf cx.ds x = .arm d j k) ∨ cx.fresh b n (.var x) = true) := by
  simp only [Ctx.slotReaches, Bool.and_eq_true, Bool.or_eq_true] at h
  refine ⟨h.1, h.2.imp_left fun h => ?_⟩
  cases hs : siteOf cx.ds x <;> simp [hs] at h
  exact ⟨_, _, _, rfl⟩

/-- What a value that is only lent rests on in the block that it enters. Before the
edge, the loans from slots were `loans₀`. A parameter gets the loan of its argument
under the name its contract has for it, and a carried variable keeps its own. -/
theorem goto_loans {cx : Ctx} {b n t : Nat} {tb : Block} {args : Array Atom} {arm : ArmCtx} {env env' : Env}
    {lent loans₀ loans : List Value} (hsites : validateSites cx = .ok ()) (hback : validateSitesBack cx = .ok ())
    (BF : BlockFacts cx t)
    (htb : cx.e.blocks[t]? = some tb)
    (harm : ∀ k (hk : k < arm.size), ∃ d j k', siteOf cx.ds arm[k].1 = .arm d j k')
    (hargs : ∀ k (hk : k < tb.params.size), cx.atomOk b n arm (args[k]?.getD (.lit .none)) tb.params[k].2 = true ∧
      cx.lentTo b n tb args k = true)
    (huses : ∀ x ∈ tb.contract.uses, cx.inScope b n x = true ∧
      (cx.stable (.var x) = true ∨ cx.slotReaches b n x = true) ∧
      cx.lenderStays t tb args x = true)
    (hsub : ∀ y, evalAtom env (substParam tb.params args y) = env'.get y)
    (hscope : ∀ x v, cx.inScope b n x = true → env.get x = some v →
      Backing cx b n env lent loans₀ (cx.fresh b n (.var x) = true) (cx.varTy x) (cx.lender x) v)
    (hpay : ∀ k (hk : k < arm.size) v, env.get arm[k].1 = some v →
      Backing cx b n env lent loans₀ True arm[k].2 (cx.argLender b arm[k].1) v)
    (hslot : cx.quietEdge b = true → loans₀ = loans) :
    ∀ x v, cx.inScope t 0 x = true → env'.get x = some v →
      Backing cx t 0 env' lent loans (cx.fresh t 0 (.var x) = true) (cx.varTy x) (cx.lender x) v := by
  obtain ⟨ht, hblk⟩ := Array.getElem?_eq_some_iff.mp htb
  have BFs := BF.scope
  have BFl := BF.lender
  simp only [htb, Option.getD_some] at BFs BFl
  have psite : ∀ k (hk : k < tb.params.size), siteOf cx.ds tb.params[k].1 = .param t k := by
    have := (sites_block hsites ht).1
    simpa only [hblk] using this
  have pty : ∀ k (hk : k < tb.params.size), cx.varTy tb.params[k].1 = tb.params[k].2 := by
    intro k hk
    have := varTy_param (psite k hk) ht (by rw [hblk]; exact hk)
    simpa only [hblk] using this
  have at_param : ∀ y k, siteOf cx.ds y = .param t k → ∃ hk : k < tb.params.size, tb.params[k].1 = y := by
    intro y k hs
    have hreal := (back_real hback (by rw [hs]; simp)).2
    rw [hs] at hreal
    obtain ⟨hb', hkk, hx⟩ := hreal
    have e : cx.e.blocks[t] = tb := hblk
    exact ⟨by rw [← e]; exact hkk, by simpa only [e] using hx⟩
  have keep : ∀ y, (∀ k, siteOf cx.ds y ≠ .param t k) → substParam tb.params args y = .var y := by
    intro y hy
    unfold substParam
    split
    · rename_i k hk
      obtain ⟨hkp, hky, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hk
      exact absurd ((beq_iff_eq.mp hky) ▸ psite k hkp) (hy k)
    · rfl
  have argument : ∀ k (hk : k < tb.params.size) z, args[k]?.getD (.lit .none) = .var z →
      (∃ k', ∃ hk' : k' < arm.size, arm[k'].1 = z ∧ arm[k'].2 = tb.params[k].2) ∨
      cx.inScope b n z = true ∧ cx.varTy z = tb.params[k].2 := by
    intro k hk z hz
    have ha := (hargs k hk).1
    rw [hz] at ha
    simp only [Ctx.atomOk] at ha
    split at ha
    · rename_i y' u hf
      obtain ⟨hp, k', hk', hk2, -⟩ := Array.find?_eq_some_iff_getElem.mp hf
      exact .inl ⟨k', hk', by rw [hk2]; simpa using hp, by rw [hk2]; simpa using ha⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at ha; exact .inr ha
  -- A name in scope on arrival stands for one in scope before the edge.
  have back : ∀ y z, cx.inScope t 0 y = true → substParam tb.params args y = .var z →
      (∀ d j k, siteOf cx.ds z ≠ .arm d j k) → cx.inScope b n z = true := by
    intro y z hy hz hna
    by_cases hp : ∃ k, siteOf cx.ds y = .param t k
    · unfold substParam at hz
      split at hz
      · rename_i k hk
        obtain ⟨hkp, -, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hk
        have ha : args[k]?.getD (.lit .none) = .var z := by
          cases h : args[k]? with
          | some a => simpa [h] using hz
          | none =>
            have := (hargs k hkp).1
            simp [h, Ctx.atomOk, Lit.fits] at this
        rcases argument k hkp z ha with ⟨k', hk', rfl, -⟩ | h
        · obtain ⟨d, j, k2, hs⟩ := harm k' hk'
          exact absurd hs (hna d j k2)
        · exact h.1
      · rename_i hn
        obtain ⟨k, hk⟩ := hp
        obtain ⟨hkp, hky⟩ := at_param y k hk
        have := Array.findIdx?_eq_none_iff.mp hn _ (Array.getElem_mem hkp)
        simp [hky] at this
    · have hnp : ∀ k, siteOf cx.ds y ≠ .param t k := fun k e => hp ⟨k, e⟩
      rw [keep y hnp] at hz
      obtain rfl := Atom.var.inj hz
      exact (huses y (Array.contains_iff_mem.mp (carried htb hy hnp))).1
  intro x v hx hv
  have ev := hsub x
  rw [hv] at ev
  by_cases hp : ∃ k, siteOf cx.ds x = .param t k
  · obtain ⟨k, hk⟩ := hp
    obtain ⟨hkp, rfl⟩ := at_param x k hk
    obtain ⟨ha, hle⟩ := hargs k hkp
    have hsk : substParam tb.params args tb.params[k].1 = args[k]?.getD (.var tb.params[k].1) := by
      unfold substParam
      split
      · rename_i k' hk'
        obtain ⟨hkp', hky, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hk'
        have := psite k' hkp'
        rw [beq_iff_eq.mp hky, hk] at this
        obtain rfl := (Site.param.inj this).2
        rfl
      · rename_i hn
        have := Array.findIdx?_eq_none_iff.mp hn _ (Array.getElem_mem hkp)
        simp at this
    rw [hsk] at ev
    rw [pty k hkp]
    cases harg : args[k]? with
    | none => simp [harg, Ctx.atomOk, Lit.fits] at ha
    | some a =>
    rw [harg, Option.getD_some] at ha ev
    cases a with
    | lit l => exact .lit (by simpa [Ctx.atomOk, Ctx.kind] using ha)
    | var z =>
      have ez : env.get z = some v := ev
      -- What the argument rests on before the edge.
      obtain ⟨ok, B, hok⟩ : ∃ ok, Backing cx b n env lent loans₀ ok tb.params[k].2 (cx.argLender b z) v ∧
          (cx.slotReaches b n z = true → ok) := by
        rcases argument k hkp z (by rw [harg]; rfl) with ⟨k', hk', rfl, e⟩ | ⟨h1, h2⟩
        · exact ⟨True, e ▸ hpay k' hk' v ez, fun _ => trivial⟩
        · have na := (NotAhead.of_scope h1).2
          have e : cx.argLender b z = cx.lender z := by
            unfold Ctx.argLender
            split
            · rename_i d j k' hs; exact absurd hs (na d j k')
            · rfl
          refine ⟨_, by rw [e, ← h2]; exact hscope z v h1 ez, fun hr => ?_⟩
          exact (quiet_iff hr).2.resolve_left fun ⟨d, j, k', hs⟩ => na d j k' hs
      refine ⟨B.unowned, B.task, fun hb => ?_⟩
      have hl : cx.p.lent tb.params[k].2 = true := borrowish_lent hb
      have L := lender_param hk (by rw [pty k hkp]; exact hl)
      rw [htb, Option.bind_some, pty k hkp, ite_eq_left hb] at L
      simp only [Ctx.lentTo, harg, Option.getD_some, Array.getElem?_eq_getElem hkp, hl, Bool.not_true,
        Bool.false_or] at hle
      rcases B.rests hb with R | R
      · exact .inl R
      rw [L]
      cases hlo : tb.loan tb.params[k].1 with
      | none =>
        rw [hlo] at hle
        match hal : cx.argLender b z, R, hle with
        | some .caller, R, _ => exact .inr R
        | some .slot, _, hle => simp at hle
        | some (.held _), _, hle => cases hle
      | some l' =>
        obtain ⟨hnc, hh⟩ := BFl _ l' hlo
        have ahead : ∀ h, some l' = some (.held h) → NotAhead cx t 0 h :=
          fun h e => .of_scope (BFs h (hh h (Option.some.inj e)))
        rw [hlo] at hle
        match hal : cx.argLender b z, R, hle with
        | some .caller, R, _ => exact Rests.of_lent R (by simp) ahead
        | some .slot, R, hle =>
          simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at hle
          obtain ⟨rfl, hr⟩ := hle
          exact .inr fun _ => hslot (quiet_iff hr).1 ▸ R (hok hr)
        | some (.held h₀), R, hle =>
          match l', hnc, hh, ahead, hle with
          | .held h, _, _, ahead, hle =>
            have e := beq_iff_eq.mp hle
            refine .inr ⟨ahead h rfl, fun hs w hw => ?_⟩
            have := hsub h
            rw [e, hw] at this
            exact R.2 (back h h₀ hs e R.1.2) w this
          | .slot, _, _, _, hle => cases hle
          | .caller, hnc, _, _, _ => exact absurd rfl hnc
  · -- A carried variable is what it was.
    have hnp : ∀ k, siteOf cx.ds x ≠ .param t k := fun k e => hp ⟨k, e⟩
    rw [keep x hnp] at ev
    obtain ⟨sc, st, stay⟩ := huses x (Array.contains_iff_mem.mp (carried htb hx hnp))
    have B := hscope x v sc ev
    refine ⟨B.unowned, B.task, fun hb => ?_⟩
    rcases B.rests hb with R | R
    · exact .inl R
    match hal : cx.lender x, R with
    | some .caller, R => exact .inr R
    | some .slot, R =>
      have hr := st.resolve_left (by rw [not_stable hal]; simp)
      obtain ⟨hq, ⟨d, j, k, e⟩ | hf⟩ := quiet_iff hr
      · rw [not_inScope_arm e] at sc; cases sc
      · exact .inr fun _ => hslot hq ▸ R hf
    | some (.held z), R =>
      have hz : (∀ j, siteOf cx.ds z ≠ .stmt t j) ∧ substParam tb.params args z = .var z := by
        simp only [Ctx.lenderStays, hal] at stay
        cases hsz : siteOf cx.ds z with
        | none => exact ⟨by simp, keep z (by simp [hsz])⟩
        | arm d j k => exact absurd hsz (R.1.2 d j k)
        | stmt d j =>
          simp only [hsz, bne_iff_ne] at stay
          exact ⟨fun j' e => stay (Site.stmt.inj e).1, keep z (by simp [hsz])⟩
        | param d j =>
          simp only [hsz, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at stay
          refine ⟨by simp, stay.elim (fun hd => keep z fun k e => ?_) id⟩
          rw [hsz] at e; exact hd (Site.param.inj e).1
      refine .inr ⟨⟨fun j hj => absurd hj (hz.1 j), R.1.2⟩, fun hs w hw => ?_⟩
      have := hsub z
      rw [hz.2, hw] at this
      exact R.2 (back z z hs hz.2 R.1.2) w this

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
    (hsize : fr.env.size = (p.entry fr.entry).vars.size) {loans₀ : List Value}
    (hsites : ∀ k (hk : k < arm.size), ∃ d j k', siteOf (ctxOf p fr.entry).ds arm[k].1 = .arm d j k')
    (hscope : ∀ x v, (ctxOf p fr.entry).inScope fr.block (p.entry fr.entry).blocks[fr.block].stmts.size x = true →
      fr.env.get x = some v → Backing (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size
        fr.env fr.lent loans₀
        ((ctxOf p fr.entry).fresh fr.block (p.entry fr.entry).blocks[fr.block].stmts.size (.var x) = true)
        ((ctxOf p fr.entry).varTy x) ((ctxOf p fr.entry).lender x) v)
    (hpay : ∀ k (hk : k < arm.size) v, fr.env.get arm[k].1 = some v →
      Backing (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size
        fr.env fr.lent loans₀ True arm[k].2 ((ctxOf p fr.entry).argLender fr.block arm[k].1) v)
    (hslot : (ctxOf p fr.entry).quietEdge fr.block = true → loans₀ = fr.loans) :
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
    haccept, hctx.bind _ (hctx.eval hvs), goto_loans (args := t.args) (arm := arm) (env := fr.env) (loans₀ := loans₀)
      G.entry.sites G.entry.back BF (by simpa [ctxOf_e] using htb) hsites (fun k hk => ?_) (fun x hx => ?_) hsub
      hscope hpay hslot⟩
  rotate_left 5
  · have := forIdx_ok hargs k (by omega)
    simp only [Except.bind_unit_ok, req_ok] at this
    simpa [Array.getElem?_eq_getElem hk] using this
  · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
    have := forIdx_ok huses j hj
    simpa only [Array.getElem?_eq_getElem hj, Option.getD_some, Except.bind_unit_ok, req_ok, Bool.or_eq_true] using this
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
    {payload : List Value} {acquired : List Value}
    (hpl : payload.length = tys.size)
    (hpty : ∀ k (h1 : k < payload.length) (h2 : k < tys.size), p.subsetTy tys[k] = true →
      p.Fits payload[k] tys[k])
    (haccept : ec ∈ (ctxOf p fr.entry).c.ctxs) (hctx : fr.env.InCtx ec)
    (hpayload : payload.all (·.inCtx ec) = true)
    (henv : EnvOk p (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size fr.env)
    (hheld : (fr.held ++ acquired).Perm (flat (Env.bind fr.env arm.binds.toList payload) (S ++ pickVars arm.binds give)))
    (hsize : fr.env.size = (p.entry fr.entry).vars.size)
    (hfacts : ArmFacts p fr.entry store fr.env known) {loans₀ : List Value}
    (hscope : ∀ x v, (ctxOf p fr.entry).inScope fr.block (p.entry fr.entry).blocks[fr.block].stmts.size x = true →
      fr.env.get x = some v → Backing (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size
        fr.env fr.lent loans₀
        ((ctxOf p fr.entry).fresh fr.block (p.entry fr.entry).blocks[fr.block].stmts.size (.var x) = true)
        ((ctxOf p fr.entry).varTy x) ((ctxOf p fr.entry).lender x) v)
    (hpay : ∀ k (h1 : k < payload.length) (h2 : k < tys.size),
      Backing (ctxOf p fr.entry) fr.block (p.entry fr.entry).blocks[fr.block].stmts.size
        fr.env fr.lent loans₀ True tys[k] ((ctxOf p fr.entry).payLender fr.block) payload[k])
    (hslot : (ctxOf p fr.entry).quietEdge fr.block = true → loans₀ = fr.loans) :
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
    haccept (hctx.bind _ hpayload) hheld (by rw [Env.size_bind]; exact hsize) (loans₀ := loans₀)
    (fun k hk => by
      have hk1 : k < arm.binds.size := by simp at hk; omega
      exact ⟨_, _, _, by simp only [Array.getElem_zip]; exact hsite k hk1⟩)
    (fun x v hx hv => by
      have e := hkeep x (not_arm_of_scope hx)
      exact (hscope x v hx (e ▸ hv)).weaken (List.Subset.refl _) id fun z hz => hkeep z (not_arm_of_scope hz))
    (fun k hk v hv => by
      have hk1 : k < arm.binds.size := by simp at hk; omega
      have hk2 : k < tys.size := by simp at hk; omega
      simp only [Array.getElem_zip] at hv ⊢
      obtain rfl := Option.some.inj ((hget k hk1).symm.trans hv)
      have : (ctxOf p fr.entry).argLender fr.block arm.binds[k] = (ctxOf p fr.entry).payLender fr.block := by
        simp only [Ctx.argLender, hsite k hk1]
      rw [this]
      exact (hpay k (by omega) hk2).weaken (List.Subset.refl _) id fun z hz => hkeep z (not_arm_of_scope hz))
    hslot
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
