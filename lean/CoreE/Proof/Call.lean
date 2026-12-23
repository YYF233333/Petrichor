/-
Theorem 2, step 4: a call. Core-E pushes the callee's run; Core-K pushes its
frame after the call's checks.
-/
import CoreE.Proof.Lends
import CoreE.Proof.Start

namespace CoreE
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {ks : CoreK.State} {tr : List Event}
  {evs : List EV} {as : List Atom}

private theorem suspend (A : Agrees cx ke T W eid σ st c fr vs)
    {f : UInt32} {l : Loc} {ce : Contract} {rest : List (Nat × VarId)}
    (hc : c.ctl = .exec (.direct f) l as) (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as)
    (ht : takeS c.held as (cx.sig.ownPos ce.inputs).toList = some rest) :
    ∃ he hk, takeAt st.held evs (cx.sig.ownPos ce.inputs).toList = some he ∧
      eraseAll fr.held (pickTokens (evs.map EV.v) (cx.sig.ownPos ce.inputs)) = some hk ∧
      hk.Perm (he.flatMap (·.val.tokens)) ∧
      Agrees cx ke T W eid σ { st with held := he, loans := [] } (callCfg cx c as ce rest)
        { fr with held := hk, loans := [] } vs := by
  obtain ⟨he, heq, sub, hr, keep, hp⟩ := take_results A hv (.refl _) A.held ht
  obtain ⟨hk, hkq, hperm⟩ := eraseAll_perm (A.ledger.trans hp)
  refine ⟨he, hk, heq, hkq, hperm, { A with
    loans := rfl
    held := hr
    agree := agree_forget (agree_forget (Agree.keep keep A.agree (fun _ h => h) (fun _ _ _ h => mem_live_gam h)) _) _
    distinct := fun a ha b hb => A.distinct a (sub.subset ha) b (sub.subset hb)
    unique := A.unique.sublist (sub.map _)
    vals := fun a ha => A.vals a (sub.subset ha)
    ledger := hperm
    tags := fun a ha => A.tags a (sub.subset ha)
    kont := ?_ }⟩
  have k := A.kont
  simp only [KontOk, hc] at k
  obtain ⟨vf, hvf, hkr⟩ := k
  exact ⟨vf, hvf, KontRel.keep keep hkr (fun _ h => mem_live_sk h) hvf A.kontTags⟩

-- Computing ownership follows base classes. Changing the entries leaves

variable {wit : Nat → Wit} {f : UInt32} {l : Loc} {blk : Block} {tail : List CoreK.Frame}

/-- Each context argument reads the caller's context variable. The callee
accepts every context in which the caller runs. -/
private theorem callee_start {fe : EEntry} {ce : Contract} {i : Nat} {vals : List Value}
    (A : Agrees cx ke T W eid σ st c fr vs) (hw : WitOk cx.p es wit)
    (he : cx.p.entries[i]? = some fe) (hc : cx.sig.contractOf fe.name = some ce)
    (ha : evalAtoms fr.env as = some vals) (hlen : as.length = ce.inputs.size)
    (hall : cx.c.ctxs.all (ce.ctxs.contains ·) = true)
    (hctx : ∀ at_ ∈ as.zip ce.inputs.toList, cx.sig.kindOf at_.2 = .ctx →
      ∃ cv, c.ctxVar = some cv ∧ at_.1 = .var cv) :
    let w := wit i
    i < cx.p.entries.size ∧ es[i]? = some w.ke ∧ w.ke.name = fe.name ∧
    SimRel w.cx w.ke w.T w.W i (startE cx.p fe vals st.store, tr)
      (⟨[enter (kprog cx es) i vals (pickTokens vals (cx.sig.ownPos ce.inputs))], st.store, .run⟩, tr) := by
  obtain ⟨hid, hfe⟩ := Array.getElem?_eq_some_iff.mp he
  obtain ⟨_, hwf, hwc, hke, low⟩ := hw i hid
  rw [hfe] at hwf hwc
  have hce := Option.some.inj (hwc.symm.trans hc)
  have hname := low.name.trans (congrArg EEntry.name hwf)
  have htys := low.head.1
  rw [hwf, hce] at htys
  have hent : cx.p.entry i = fe := by simp [EProgram.entry, he]
  obtain ⟨hv, hget⟩ := evalAtoms_spec ha
  have hlen' : vals.length = (cx.p.entry i).params.length := by
    rw [hent, hv, hlen, ← Array.length_toList, ← htys, List.length_map]
  have fits : CtxFits cx.p i vals := by
    intro d hd
    rw [hent] at hd ⊢
    have := Option.some.inj (hd.symm.trans hc)
    subst d
    intro pv hpv hk
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hpv
    rw [List.getElem_zip] at hk ⊢
    rw [List.length_zip] at hj
    have hm := List.getElem_mem (l := as.zip (fe.params.map (·.2))) (n := j)
      (by rw [List.length_zip, List.length_map]; omega)
    rw [List.getElem_zip, List.getElem_map] at hm
    simp only [htys] at hm
    obtain ⟨cv, hcv, heq⟩ := hctx _ hm hk
    obtain ⟨_, k, n, _, hval, hmem⟩ := A.runCtx cv hcv
    have hread := hget j (by omega) (by omega)
    rw [show as[j]'(by omega) = .var cv from heq, hval] at hread
    exact ⟨k, n, (Option.some.inj hread).symm, List.contains_iff_mem.mp (List.all_eq_true.mp hall _ hmem)⟩
  have R := (start_rel cx.p es wit i vals st.store hw hid hlen' fits).2.1
  have hkc : (kprog cx es).contractOf ((kprog cx es).entry i).name = some ce := by
    simp only [Program.entry, kprog, hke, Option.getD_some, hname]
    exact hc
  change SimRel _ _ _ _ i (startE cx.p (cx.p.entry i) vals st.store, [])
    (start (kprog cx es) i vals st.store, []) at R
  rw [hent] at R
  simp only [start, hkc, Option.getD_some, show (kprog cx es).ownPos = cx.sig.ownPos from
    ownPos_entries cx.sig es] at R
  exact ⟨hid, hke, hname, rfl, rfl, rfl, R.2.2.2⟩

private theorem impl_direct {ss : List Stmt} {ed : Edge}
    (hi : OpImpl cx ke T W c [] ss ed) (hc : c.ctl = .exec (.direct f) l as) :
    ss = [] ∧ ∃ fe ce rest arms, ed = .call (.op (opRef fe.name f)) as.toArray l arms ∧
      cx.p.entries[f.toNat]? = some fe ∧ cx.sig.contractOf fe.name = some ce ∧
      cx.c.ctxs.all (ce.ctxs.contains ·) = true ∧
      (∀ at_ ∈ as.zip ce.inputs.toList, cx.sig.kindOf at_.2 = .ctx →
        ∃ cv, c.ctxVar = some cv ∧ at_.1 = .var cv) ∧
      takeS c.held as (cx.sig.ownPos ce.inputs).toList = some rest ∧ as.length = ce.inputs.size := by
  cases hi with
  | direct he hfe hce _ hall hctx ht _ _ hlen =>
    rw [hc] at he
    cases he
    exact ⟨rfl, _, _, _, _, rfl, hfe, hce, hall, hctx, ht, hlen⟩
  | _ => simp_all

private def Callers (p : EProgram) (wit : Nat → Wit) (u : Run) (tail : List CoreK.Frame) : Prop :=
  LRel (fun (cl : Caller × Nat) fr => cl.1.entry < p.entries.size ∧
    CallerMatch (wit cl.1.entry) cl.1.entry cl.2 cl.1.st fr)
    (u.calls.zip (u.entry :: u.calls.map (·.entry))) tail

/-- At the call edge the old top becomes the first suspended caller.
The entry paired with each older caller stays the same. -/
private theorem direct_step {w : Wit} {u : Run}
    (hw : WitOk w.cx.p es wit) (hid : u.entry < w.cx.p.entries.size) (hcur : wit u.entry = w)
    (prev : Callers w.cx.p wit u tail)
    (A : Agrees w.cx w.ke w.T w.W u.entry σ u.top c fr vs)
    (he : u.top.ctl = .exec (.direct f) evs) (hc : c.ctl = .exec (.direct f) l as)
    (hv : LRel (VAgree (Match.ctx σ u.top c fr)) evs as)
    (hb : w.ke.blocks[fr.block]? = some blk)
    (hi : OpImpl w.cx w.ke w.T w.W c [] (blk.stmts.toList.drop fr.pc) blk.edge)
    (hp : failedPre w.cx.p u.top (.direct f) evs = none)
    (hs : ks.stack = fr :: tail) (hrun : u.top.status = .run) (hr : ks.status = .run)
    (hstore : u.top.store = ks.store) (F : Fair (kprog w.cx es) h (ks, tr)) :
    SimRelP w.cx.p wit (callE w.cx.p u f evs, tr) (tK (kprog w.cx es) h (ks, tr)) := by
  obtain ⟨hss, fe, ce, rest, arms, hed, hfe, hce, hall, hctx, ht, hlen⟩ := impl_direct hi hc
  have ha : evalAtoms fr.env as = some (evs.map EV.v) := evalAtoms_of_lrel hv
  obtain ⟨hfid, hkf, hname, startRel⟩ := callee_start (tr := tr) A hw hfe hce ha hlen hall hctx
  obtain ⟨heldE, heldK, htake, herase, hperm, A'⟩ := suspend A hc hv ht
  have caller : CallerMatch w u.entry f.toNat { u.top with held := heldE, loans := [] }
      { fr with held := heldK, loans := [] } := by
    refine ⟨hrun, ⟨f, evs, c, l, as, fe, ce, rest, blk, σ, vs, he, hc, hfe, hce, ht, hb, hi, A'⟩, ?_⟩
    intro f' args' e
    change u.top.ctl = _ at e
    rw [he] at e
    cases e
    rfl
  rw [← hcur] at caller
  have hke := (hw u.entry hid).2.2.2.1
  rw [hcur] at hke
  have hblk : fr.blk (kprog w.cx es) = blk := by
    simp [CoreK.Frame.blk, Program.entry, A.entry, hke, hb]
  have hn : ¬ fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp hss
  have hcc : w.cx.p.sigma.contractOf fe.name = some ce := hce
  have hkc : (kprog w.cx es).contractOf (wit f.toNat).ke.name = some ce := by
    rw [hname]
    exact hce
  have hpre : ((kprog w.cx es).callPresOf ce).all
      (·.holds (kprog w.cx es) ks.store (evs.map EV.v)) = true := by
    change (w.cx.p.sigma.callPresOf ce).all (·.holds w.cx.p.sigma ks.store (evs.map EV.v)) = true
    rw [← hstore]
    simpa [failedPre, hfe, contract, hcc] using hp
  let callee := enter (kprog w.cx es) f.toNat (evs.map EV.v)
    (pickTokens (evs.map EV.v) (w.cx.sig.ownPos ce.inputs))
  -- What the call lends somebody holds, on both sides.
  have dead : ({ fr with held := heldK } : CoreK.Frame).lends false as.toArray (evs.map EV.v)
      ((List.range as.length).filter fun j => (kprog w.cx es).isBorrow (ce.inputs[j]?.getD noRef)) = true :=
    F.guard hr fun hg inp => by
      simp [step, hr, hs, hblk, hn, execEdge, hed, opRef, hkf, hkc, ha, hpre,
        show (kprog w.cx es).ownPos = w.cx.sig.ownPos from ownPos_entries w.cx.sig es, herase, hg, CoreK.State.stuck]
  have lends := lends_of (st := { u.top with held := heldE }) (fr := { fr with held := heldK }) A.lent A.loans hperm hv dead
  have borrow : (kprog w.cx es).isBorrow = w.cx.p.sigma.isBorrow := by
    funext t; simp only [Program.isBorrow, kindOf_entries]; rfl
  rw [borrow, ← hv.length_eq] at lends
  have hK : tK (kprog w.cx es) h (ks, tr) =
      ({ ks with stack := callee :: { fr with held := heldK, loans := [] } :: tail }, tr) := by
    rw [tK_quiet hr (by simp [eventK, hr, hs, hblk, hn, hed]) (by simp [waitsK, hr, hs, hblk, hn, hed])]
    simp [step, hr, hs, hblk, hn, execEdge, hed, opRef, hkf, hkc, ha, hpre,
      show (kprog w.cx es).ownPos = w.cx.sig.ownPos from ownPos_entries w.cx.sig es, herase, dead, callee]
  rw [hK]
  change takeAt u.top.held evs (w.cx.p.sigma.ownPos ce.inputs).toList = some heldE at htake
  simp only [callE, EProgram.entry, hfe, Option.getD_some, contract, hcc, htake, lends, Bool.not_true,
    Bool.false_eq_true, ite_false]
  refine ⟨hfid, ?_, fun _ => .cons ⟨hid, caller⟩ prev⟩
  simp only [List.take_succ_cons, List.take_zero, hr, ← hstore]
  exact startRel

/-- Σ admits at most one call precondition. A ground check omitted by
the lowering already holds on the caller's operands. -/
private theorem call_checks (es : Array Entry) (hsig : checkSigma cx.sig = .ok ())
    (ha : evalAtoms fr.env as = some (evs.map EV.v)) (hstore : st.store = ks.store) (f : UInt32) :
    (opChecks cx (.direct f) as = [] ∧ failedPre cx.p st (.direct f) evs = none) ∨
    ∃ pr, opChecks cx (.direct f) as = [(pr.inst as.toArray, pr.fault)] ∧
      failedPre cx.p st (.direct f) evs =
        if (pr.inst as.toArray).test (kprog cx es) ks.store fr.env then none else some pr := by
  have hlen : cx.sig.callPres.length ≤ 1 := (sigma_rows hsig).callPres
  have short (ce : Contract) : (cx.sig.callPresOf ce).length ≤ 1 := by
    unfold Program.callPresOf
    split
    · exact hlen
    · simp
  have htest (pr : Pre) : (pr.inst as.toArray).test (kprog cx es) ks.store fr.env =
      pr.holds cx.p.sigma st.store (evs.map EV.v) := by
    rw [← hstore, Pre.test_inst (by simpa using ha : evalAtoms fr.env as.toArray.toList = some (evs.map EV.v))]
    rfl
  let ce := contract cx.p ((cx.p.entries[f.toNat]?).getD default)
  have hn := short ce
  simp only [opChecks, failedPre, List.nil_append, ← show cx.sig = cx.p.sigma from rfl]
  cases hpres : cx.sig.callPresOf ce with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons pr ps =>
    rw [hpres] at hn
    obtain rfl : ps = [] := by simpa using hn
    by_cases hg : (pr.inst as.toArray).ground = true
    · have hh := (htest pr).symm.trans (Fact.ground_holds hg _ _ _)
      left
      simp [hg, hh, LCx.sig]
    · right
      refine ⟨pr, by simp [hg], ?_⟩
      rw [htest]
      cases ht : pr.holds cx.p.sigma st.store (evs.map EV.v) <;> simp [LCx.sig, ht]

/-- All variables in the instantiated fact, including slot locators, occur
among the operands that already evaluated. -/
private theorem check_vars (pr : Pre) {vals : List Value} (ha : evalAtoms fr.env as = some vals) :
    ((pr.inst as.toArray).vars.all fun y => (fr.env.get y).isSome) = true := by
  obtain ⟨hlen, hread⟩ := evalAtoms_spec ha
  apply List.all_eq_true.mpr
  intro y hy
  simp only [Fact.vars, Pre.inst, List.toList_toArray, List.flatMap_map, List.mem_flatMap] at hy
  obtain ⟨leaf, _, hm⟩ := hy
  have arg : ∃ i : Nat, as.toArray[i]?.getD (.lit .none) = .var y := by
    cases leaf with
    | val a =>
      cases a with
      | lit => cases hm
      | arg i =>
        refine ⟨i, ?_⟩
        cases he : as.toArray[i]?.getD (.lit .none) <;>
          simp only [he, CArg.ofAtom, List.mem_singleton, List.not_mem_nil] at hm
        rw [hm]
    | read s ts args =>
      simp only [List.mem_filterMap, List.mem_map] at hm
      obtain ⟨a, ⟨v, _, he⟩, ha⟩ := hm
      cases a <;> cases ha
      cases v with
      | lit => contradiction
      | arg i => exact ⟨i, he⟩
  obtain ⟨i, hi⟩ := arg
  by_cases h : i < as.length
  · have hr := hread i h (by omega)
    simp [h] at hi
    rw [hi] at hr
    exact Option.isSome_iff_exists.mpr ⟨_, hr⟩
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt h)] at hi

private theorem tP_call {p : EProgram} {u : Run} (hrun : u.top.status = .run)
    (he : u.top.ctl = .exec (.direct f) evs) :
    tP p h (u, tr) = (stepP p u (h tr), tr) := by
  simp [tP, tstep, traced, hrun, eventE, waitsE, he]

/-- A call. -/
theorem step_call :
    ∀ (p : EProgram) (es : Array Entry) (wit : Nat → Wit) (h : THost) (x : Run × List Event)
      (y : CoreK.State × List Event),
      StackSetting p es wit → SimRelP p wit x y → Fair { p.sigma with entries := es } h y → x.1.top.status = .run →
      (∃ f args, x.1.top.ctl = .exec (.direct f) args) → SimOneP p es wit h x y := by
  rintro p es wit h ⟨u, tr⟩ ⟨s, tr'⟩ H ⟨hid, ⟨htr, hst, hstore, hm⟩, prev⟩ F hrun ⟨f, args, he⟩
  simp only at hid htr hst hstore hm prev hrun he
  subst tr'
  obtain ⟨hp, _, _, hke, low⟩ := H.wit u.entry hid
  subst p
  replace F : Fair (kprog (wit u.entry).cx es) h (s, tr) := F
  generalize hw : wit u.entry = w at *
  obtain ⟨c, fr, htop, hm⟩ := hm hrun
  rcases hm with ⟨σ, vs, M⟩ | E
  case inr =>
    obtain ⟨_, _, _, _, _, _, hnext, _⟩ := E.next
    rw [he] at hnext
    cases hnext
  let tail := s.stack.drop 1
  have callers : Callers w.cx.p wit u tail := prev hrun
  have hs : s.stack = fr :: tail := by
    have eq := List.take_append_drop 1 s.stack
    rw [htop] at eq
    exact eq.symm
  have hr : s.status = .run := hst.symm.trans hrun
  obtain ⟨l, as, hc, hv⟩ : ∃ l as, c.ctl = .exec (.direct f) l as ∧
      LRel (VAgree (Match.ctx σ u.top c fr)) args as := by
    have rel := M.ctl
    rw [he] at rel
    cases e : c.ctl <;> rw [e] at rel <;> simp [CtlRel] at rel
    obtain ⟨rfl, hv⟩ := rel
    exact ⟨_, _, rfl, hv⟩
  obtain ⟨blk, hb, hi⟩ := codeAt_first M.code (by simp [hc])
  have hop := impl_exec hi hc
  have ha : evalAtoms fr.env as = some (args.map EV.v) := evalAtoms_of_lrel hv
  right
  rw [tP_call hrun he, show { w.cx.p.sigma with entries := es } = kprog w.cx es from rfl]
  rcases call_checks es (cx := w.cx) H.sigma ha hstore f with ⟨hcs, hp⟩ | ⟨pr, hcs, hp⟩
  · rw [hcs] at hop
    simp only [stepP, hrun, he, hp]
    refine ⟨0, direct_step H.wit hid hw callers M.toAgrees he hc hv hb hop hp hs hrun hr hstore F, ?_⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact Or.inl rfl
  rw [hcs] at hop
  generalize hss : blk.stmts.toList.drop fr.pc = ss, hedge : blk.edge = ed at hop
  cases hop with
  | @check _ _ _ _ _ _ _ r ok good bad dest hc' hfail _ _ hfresh _ hgood _ hcall _ hbad =>
    rw [hc] at hc'
    cases hc'
    obtain ⟨err, herr, himpl⟩ := low.blocks _ _ hbad
    have hblk : fr.blk (kprog w.cx es) = blk := by
      simp [CoreK.Frame.blk, Program.entry, M.entry, hke, hb]
    obtain ⟨hpc, hstmt, hend⟩ := stmt_at hss
    have hmem := hstmt ▸ Array.getElem_mem_toList hpc
    have hvars := check_vars pr ha
    generalize htest : (pr.inst as.toArray).test (kprog w.cx es) s.store fr.env = b at hp
    let fr1 : CoreK.Frame := { fr with pc := fr.pc + 1, env := Env.bind fr.env [ok] [.bool b] }
    let fr2 : CoreK.Frame := { fr1 with block := (if b then good else bad).toNat, pc := 0 }
    obtain ⟨hbound, A, hv'⟩ := bind_result low M.toAgrees hc hb hmem hfresh (.bool b) fr2.block 0
    have hv' := hv' hv (by simpa only [he, Ctl.evs] using M.ctlTags)
    simp only [Stmt.dst] at hbound A hv'
    have reach : (pr.inst as.toArray).reaches fr = true := F.guard hr fun hg inp => by
      simp [step, hr, hs, hblk, hpc, hstmt, execStmt, hvars, hg, CoreK.State.stuck]
    have h1 : tK (kprog w.cx es) h (s, tr) = ({ s with stack := fr1 :: tail }, tr) := by
      rw [tK_quiet hr (by simp [eventK, hr, hs, hblk, hpc, hstmt]) (by simp [waitsK, hr, hs, hblk, hpc])]
      simp [step, hr, hs, hblk, hpc, hstmt, execStmt, hvars, reach, htest, fr1]
    have h2 : tK (kprog w.cx es) h ({ s with stack := fr1 :: tail }, tr) =
        ({ s with stack := fr2 :: tail }, tr) := by
      refine check_case (ks := { s with stack := fr1 :: tail }) (fr := fr1) (b := b)
        (dest := if b then dest else err) hr rfl hblk hend hedge ?_ ?_
      · simp [fr1, Env.bind_one, Env.get_set_eq hbound]
      · simp [Program.entry, fr1, M.entry, hke]
        cases b
        · exact herr
        · exact hgood
    -- The false arm reaches the error request. The true arm takes the call edge.
    refine ⟨if b then 2 else 1, ?_, ?_⟩
    · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, iter, h1, h2]
      · simp only [stepP, hrun, he, hp, Bool.false_eq_true, ite_false, raise, hfail]
        refine ⟨hid, ⟨rfl, hr.symm, hstore, fun _ => ⟨{ c with ctl := .exec (.ask r) l [.lit (.loc l)] },
          fr2, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩, fun _ => callers⟩
        simp only [hw]
        refine { toAgrees := { A with kont := by simpa only [KontOk, hc, Match.ctx] using A.kont }
                 code := Or.inl ⟨err, herr, himpl⟩
                 ctl := ⟨rfl, LRel.cons ⟨rfl, (fun _ ht => by cases ht), (fun _ hz => by cases hz), fun _ _ => .inr rfl⟩ LRel.nil⟩
                 wellScoped := by intro _ e; cases e
                 todo := fun _ _ e => by cases e
                 ctlTags := by intro ev hev t ht; simp [Ctl.evs] at hev; subst hev; cases ht }
      · simp only [ite_true] at hp
        simp only [stepP, hrun, he, hp]
        exact direct_step (ks := { s with stack := fr2 :: tail }) (fr := fr2)
          H.wit hid hw callers A he hc hv' hgood hcall hp rfl hrun hr hstore (h2 ▸ (h1 ▸ F.step).step)
    · intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 := by split at hi <;> omega
      rcases this with rfl | rfl | rfl <;> simp [iter, h1, h2, obsY]

end CoreE
