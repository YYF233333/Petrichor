import Problems.Goals
import CoreK.Proof.Edge

namespace CoreE.Problems
open CoreK

/-- Both checks fail even for a missing divisor. Core-E tests the default
value (zero), while the lowering substitutes a literal with no value. -/
private theorem prim_test {q : Prim} {pr : PrimPre} {x : CoreE.Ctx} {args : List EV} {as : List Atom}
    (hp : q.pre = some pr) (ha : LRel (VAgree x) args as) (p : Program) (store : Store) :
    let f := factOf pr.check (checkArgs pr as)
    (f.vars.all fun z => (x.envK.get z).isSome) = true ∧
      f.test p store x.envK = q.holds (args.map EV.v) := by
  have hpr : pr.check = .divisorOk ∧ pr.args = [1] := by
    cases q <;> simp [Prim.pre] at hp <;> simp [← hp]
  simp only [Prim.holds, hp, checkArgs, hpr.1, hpr.2]
  cases ha with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ tail =>
    cases tail with
    | nil => exact ⟨rfl, rfl⟩
    | @cons v a _ _ h _ =>
      change ((factOf .divisorOk [a]).vars.all fun z => (x.envK.get z).isSome) = true ∧
        (factOf .divisorOk [a]).test p store x.envK = (Prim.divisorOk.eval [v.v] == some (.bool true))
      constructor
      · cases a with
        | lit => rfl
        | var z =>
          have hv : x.envK.get z = some v.v := h.1
          simp [Fact.vars, factOf, CArg.ofAtom, hv]
      · simp [Fact.test, factOf, CArg.value_ofAtom, h.1, predHolds, Prim.name_nonempty, Prim.byName_name]

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {c : Cfg} {fr : CoreK.Frame} {blk : Block}
  {st : State} {σ : Nat → VarId} {vs : List EVar} {q : Prim} {args : List EV} {l : String} {as : List Atom}
  {s : CoreK.State} {tr : List Event}

private theorem impl_exec {ss : List Stmt} {ed : Edge} {o : Op}
    (hi : Impl cx ke T W c ss ed) (hc : c.ctl = .exec o l as) :
    OpImpl cx ke T W c (opChecks cx o as) ss ed := by
  cases hi with
  | silent hs _ => cases hs <;> simp_all
  | op hc' hop => rw [hc] at hc'; cases hc'; exact hop
  | _ => simp_all

private theorem op_prim {ss : List Stmt} {ed : Edge}
    (hi : OpImpl cx ke T W c [] ss ed) (hc : c.ctl = .exec (.prim q) l as) :
    ∃ x rest, ss = .pure x (cx.sig.findTy q.sig.res) (primRef q) as.toArray :: rest ∧
      cx.sig.findTy q.sig.res ≠ noRef ∧ x ∉ c.live ∧
      Impl cx ke T W { c with ctl := .ret [.var x] } rest ed := by
  cases hi with
  | prim hq hrt hx _ hnext =>
    rw [hc] at hq; cases hq
    exact ⟨_, _, rfl, hrt, hx, hnext⟩
  | _ => simp_all

/-- Both the check and the primitive bind a fresh statement result. Neither
write affects a holding, the current scope, a continuation or the context. -/
private theorem bind_result {stmt : Stmt} (hL : Lowered cx ke T W)
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec (.prim q) l as)
    (hb : ke.blocks[fr.block]? = some blk) (hm : stmt ∈ blk.stmts.toList) (hx : stmt.dst ∉ c.live)
    (v : Value) (block pc : Nat) :
    stmt.dst.toNat < fr.env.size ∧
    Agrees cx ke T W eid σ st c
      { fr with block, pc, env := Env.bind fr.env [stmt.dst] [v] } vs := by
  have hk := keeps_bindK (x := Match.ctx σ st c fr) (ys := [stmt.dst]) (ws := [v])
    (V := c.live) (n := st.tags) (vsE := vs) (by simpa using hx)
    (fun y _ ev he t ht => A.envTags y.toNat ev t he ht)
  constructor
  · rw [A.envSize]; exact (hL.binds _ _ hb).2.1 _ hm
  refine { A with
    agree := Agree.keep hk A.agree (fun _ hv => hv) (fun _ _ _ hz => mem_live_gam hz)
    vals := ?_
    envSize := by simp [A.envSize]
    kont := ?_
    runCtx := ?_ }
  · intro hh hhmem
    have hin : σ hh.tag ∈ c.live := by
      apply mem_live_held
      rw [← LRel.vars A.held]
      exact List.mem_map_of_mem (List.mem_map_of_mem hhmem)
    have hne : σ hh.tag ≠ stmt.dst := fun e => hx (e ▸ hin)
    simpa [evalAtom, Env.bind_one, Env.get_set_ne hne] using A.vals hh hhmem
  · have hkont := A.kont
    simp only [KontOk, hc] at hkont ⊢
    obtain ⟨vf, hvf, hkr⟩ := hkont
    exact ⟨vf, hvf, KontRel.keep hk hkr (fun _ hz => mem_live_sk hz) hvf A.kontTags⟩
  · intro cv hcv
    obtain ⟨⟨blk0, hb0, hin⟩, k, n, he, hv, hctx⟩ := A.runCtx cv hcv
    have hne : cv ≠ stmt.dst := fun e => (hL.inputs _ _ _ hb hb0).2.2.1 _ hm (e ▸ hin)
    refine ⟨⟨blk0, hb0, hin⟩, k, n, he, ?_, hctx⟩
    simpa [evalAtom, Env.bind_one, Env.get_set_ne hne] using hv

private theorem quiet_stmt {p : Program} {stmt : Stmt} {rest : List Stmt}
    (hr : s.status = .run) (hs : s.stack = [fr]) (hb : fr.blk p = blk)
    (hss : blk.stmts.toList.drop fr.pc = stmt :: rest)
    (hq : match stmt with | .check .. | .pure .. => True | _ => False) :
    stmt ∈ blk.stmts.toList ∧ blk.stmts.toList.drop (fr.pc + 1) = rest ∧
      tK p h (s, tr) = (execStmt p s fr [] stmt, tr) := by
  obtain ⟨hpc, he, hrest⟩ := stmt_at hss
  refine ⟨he ▸ Array.getElem_mem_toList hpc, hrest, ?_⟩
  have hev : eventK p s = none := by
    simp only [eventK, hr, hs, hb, hpc, dite_true, he]
    cases stmt <;> trivial
  rw [tK_quiet hr hev (by simp [waitsK, hr, hs, hb, hpc])]
  simp only [step, hr, hs, hb, hpc, dite_true, he]

private def checkArms (good bad : BlockId) : Array Arm :=
  #[{ tag := "false", binds := #[], target := { block := bad, args := #[] } },
    { tag := "true", binds := #[], target := { block := good, args := #[] } }]

private theorem check_case {p : Program} {ok : VarId} {good bad : BlockId} {b : Bool} {dest : Block}
    (hr : s.status = .run) (hs : s.stack = [fr]) (hb : fr.blk p = blk)
    (hend : blk.stmts.toList.drop fr.pc = [])
    (hedge : blk.edge = .case (.var ok) (checkArms good bad))
    (hv : fr.env.get ok = some (.bool b))
    (hdest : (p.entry fr.entry).blocks[(if b then good else bad).toNat]? = some dest) :
    tK p h (s, tr) = ({ s with stack := [{ fr with block := (if b then good else bad).toNat, pc := 0 }] }, tr) := by
  have hn : ¬ fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp hend
  have hfind : findArm (checkArms good bad) (if b then "true" else "false") =
      some { tag := if b then "true" else "false", binds := #[],
             target := { block := if b then good else bad, args := #[] } } := by
    cases b <;> rfl
  rw [tK_quiet hr (by simp [eventK, hr, hs, hb, hn, hedge]) (by simp [waitsK, hr, hs, hb, hn, hedge])]
  simp [step, hr, hs, hb, hn, execEdge, hedge, evalAtom, hv, caseTag, hfind, takeArm, goto, hdest,
    evalAtoms, Env.bind_nil_right]

/-- The same pure statement follows a check known at lowering time and a
successful check at run time. Its operands need not be well typed. -/
private theorem prim_step (H : Setting cx ke T W eid es h)
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec (.prim q) l as)
    (ha : evalAtoms fr.env as = some (args.map EV.v)) (hp : q.holds (args.map EV.v) = true)
    (hb : ke.blocks[fr.block]? = some blk)
    (hi : OpImpl cx ke T W c [] (blk.stmts.toList.drop fr.pc) blk.edge)
    (hs : s.stack = [fr]) (hr : s.status = .run) (hst : st.status = s.status) (hsto : st.store = s.store) :
    SimRel cx ke T W eid (execE cx.p cx.e st (h tr) (.prim q) args, tr) (tK (kprog cx es) h (s, tr)) := by
  obtain ⟨x, rest, hss, hty, hx, hnext⟩ := op_prim hi hc
  have hblk : fr.blk (kprog cx es) = blk := by
    simp [CoreK.Frame.blk, Program.entry, A.entry, H.entry, hb]
  obtain ⟨hm, hrest, hstep⟩ := quiet_stmt (h := h) (tr := tr) hr hs hblk hss trivial
  have hk : (kprog cx es).kindOf (cx.sig.findTy q.sig.res) = q.sig.res := findTy_kind hty
  have he : execStmt (kprog cx es) s fr []
        (.pure x (cx.sig.findTy q.sig.res) (primRef q) as.toArray) =
      match q.eval (args.map EV.v) with
      | some v => { s with stack := [{ fr with env := Env.bind fr.env [x] [v], pc := fr.pc + 1 }] }
      | none => s.stuck .badOp := by
    rcases Prim.sig_res q with hr | hr <;> simp only [hr] at hk ⊢ <;>
      simp [execStmt, ha, hk, primRef_ref, hp] <;> rfl
  rw [hstep, he]
  simp only [execE, hp, ite_true]
  cases q.eval (args.map EV.v) with
  | none => exact ⟨rfl, rfl, hsto, fun h => by cases h⟩
  | some v =>
    obtain ⟨hbound, A'⟩ := bind_result H.lowered A hc hb hm hx v fr.block (fr.pc + 1)
    simp only [Stmt.dst] at hbound A'
    refine ⟨rfl, hst, hsto, fun _ => ⟨{ c with ctl := .ret [.var x] },
      { fr with env := Env.bind fr.env [x] [v], pc := fr.pc + 1 }, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
    refine { toAgrees := { A' with kont := by simpa only [KontOk, hc, Match.ctx] using A'.kont }
             code := Or.inl ⟨blk, hb, by simp only [hrest]; exact hnext⟩
             ctl := ?_
             wellScoped := by intro _ he; cases he
             todo := fun _ _ h => by cases h
             ctlTags := by intro ev hev t ht; simp [Ctl.evs] at hev; subst hev; cases ht }
    refine LRel.cons ⟨?_, (fun _ ht => by cases ht), ?_⟩ LRel.nil
    · simp [Match.ctx, evalAtom, Env.bind_one, Env.get_set_eq hbound]
    · intro z hz hzheld
      cases hz
      obtain ⟨a, ha, he⟩ := List.any_eq_true.mp hzheld
      exact absurd (mem_live_held (List.mem_map.mpr ⟨a, ha, beq_iff_eq.mp he⟩)) hx

theorem p10 : PrimPreGoal := by
  rintro cx ke T W eid es h ⟨st, tr⟩ ⟨s, tr'⟩ H ⟨htr, hst, hsto, hm⟩ hrun ⟨q, args, pr, hc, hp⟩
  simp only at htr hst hsto hm hrun hc
  subst tr'
  obtain ⟨c, fr, hs, hm⟩ := hm hrun
  rcases hm with ⟨σ, vs, M⟩ | M
  rotate_left
  · obtain ⟨_, _, _, _, _, _, h1, -⟩ := M.next
    rw [hc] at h1; cases h1
  obtain ⟨l, as, hcc, ha⟩ : ∃ l as, c.ctl = .exec (.prim q) l as ∧
      LRel (VAgree (Match.ctx σ st c fr)) args as := by
    have := M.ctl
    rw [hc] at this
    cases hcl : c.ctl <;> rw [hcl] at this <;> simp [CtlRel] at this
    obtain ⟨rfl, ha⟩ := this
    exact ⟨_, _, rfl, ha⟩
  obtain ⟨blk, hb, hi⟩ := codeAt_first M.code (by intro _ _ _ e; rw [hcc] at e; cases e)
  have hop := impl_exec hi hcc
  have hr : s.status = .run := hst ▸ hrun
  have he : tE cx.p cx.e h (st, tr) = (execE cx.p cx.e st (h tr) (.prim q) args, tr) := by
    rw [tE_quiet hrun (by simp [eventE, hrun, hc, failedPre]) (by simp [waitsE, hc])]
    simp [stepE, hrun, hc, failedPre]
  right
  rw [he]
  let f := factOf pr.check (checkArgs pr as)
  have hchecks : opChecks cx (.prim q) as = if f.ground then [] else [(f, pr.fault)] := by
    simp [opChecks, hp, f, List.filter_cons]
    cases f.ground <;> rfl
  rw [hchecks] at hop
  obtain ⟨hvars, htest⟩ := prim_test hp ha (kprog cx es) s.store
  have hvs : evalAtoms fr.env as = some (args.map EV.v) := evalAtoms_of_lrel ha
  split at hop
  · rename_i hg
    have hh : q.holds (args.map EV.v) = true := htest.symm.trans (Fact.ground_holds hg _ _ _)
    refine ⟨0, prim_step H M.toAgrees hcc hvs hh hb hop hs hr hst hsto, ?_⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact ⟨Or.inl rfl, fun _ => by simp [iter, hs]⟩
  generalize hss : blk.stmts.toList.drop fr.pc = ss, hedge : blk.edge = ed at hop
  cases hop with
  | @check _ _ _ _ _ _ _ r ok good bad dest hc' hfail _ _ hfresh _ hgood _ hprim _ hbad =>
    rw [hcc] at hc'
    cases hc'
    obtain ⟨err, herr, himpl⟩ := H.lowered.blocks _ _ hbad
    have hblk : fr.blk (kprog cx es) = blk := by
      simp [CoreK.Frame.blk, Program.entry, M.entry, H.entry, hb]
    obtain ⟨hmem, hend, hstep⟩ := quiet_stmt (h := h) (tr := tr) hr hs hblk hss trivial
    change (f.vars.all fun z => (fr.env.get z).isSome) = true at hvars
    change f.test (kprog cx es) s.store fr.env = _ at htest
    generalize hh : q.holds (args.map EV.v) = b at htest
    let fr1 : CoreK.Frame := { fr with pc := fr.pc + 1, env := Env.bind fr.env [ok] [.bool b] }
    let fr2 : CoreK.Frame := { fr1 with block := (if b then good else bad).toNat, pc := 0 }
    obtain ⟨hbound, A⟩ := bind_result H.lowered M.toAgrees hcc hb hmem hfresh (.bool b) fr2.block 0
    simp only [Stmt.dst] at hbound A
    have h1 : tK (kprog cx es) h (s, tr) = ({ s with stack := [fr1] }, tr) := by
      rw [hstep]
      simp [execStmt, hvars, htest, fr1]
    have h2 : tK (kprog cx es) h ({ s with stack := [fr1] }, tr) = ({ s with stack := [fr2] }, tr) := by
      refine check_case (s := { s with stack := [fr1] }) (fr := fr1) (b := b)
        (dest := if b then dest else err) hr rfl hblk hend hedge ?_ ?_
      · simp [fr1, Env.bind_one, Env.get_set_eq hbound]
      · simp [Program.entry, fr1, M.entry, H.entry]
        cases b
        · exact herr
        · exact hgood
    -- The false arm stops at the error request. The true arm takes one more step for `pure`.
    refine ⟨if b then 2 else 1, ?_, ?_⟩
    · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, iter, h1, h2]
      · simp only [execE, hh, Bool.false_eq_true, ite_false, hp, Option.map_some, Option.bind_some, hfail]
        refine ⟨rfl, hst, hsto, fun _ => ⟨{ c with ctl := .exec (.ask r) l [.lit (.loc l)] },
          fr2, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
        refine { toAgrees := { A with kont := by simpa only [KontOk, hcc, Match.ctx] using A.kont }
                 code := Or.inl ⟨err, herr, himpl⟩
                 ctl := ⟨rfl, LRel.cons ⟨rfl, (fun _ ht => by cases ht), fun _ hz => by cases hz⟩ LRel.nil⟩
                 wellScoped := by intro _ he; cases he
                 todo := fun _ _ h => by cases h
                 ctlTags := by intro ev hev t ht; simp [Ctl.evs] at hev; subst hev; cases ht }
      · have ha' : evalAtoms fr2.env as = some (args.map EV.v) := by
          rw [← hvs, evalAtoms_mapM, evalAtoms_mapM]
          apply CoreK.mapM_congr
          intro a hamem
          apply evalAtom_bind_not_mem
          rintro z rfl hz
          obtain rfl := List.mem_singleton.mp hz
          apply hfresh
          rw [Cfg.live, List.mem_eraseDups, hcc]
          exact List.mem_append_right _ (mem_atomVars.mpr hamem)
        exact prim_step H A hcc ha' hh hgood hprim rfl hr hst hsto
    · intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 := by split at hi <;> omega
      rcases this with rfl | rfl | rfl <;> simp [iter, h1, h2, obsY, hs]

end CoreE.Problems
