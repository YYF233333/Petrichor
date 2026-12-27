/-
Theorem 2, step 4: a call, of an entry by its name or through a slot. Core-E
pushes the callee's run; Core-K pushes its frame after the call's checks. Both go
by one contract (`EProgram.callOf`), and enter the entry that the call names or
that the receiver's class selects (`EProgram.entered`).
-/
module

public import CoreE.Proof.Checks
public import CoreE.Proof.Start
import all CoreK.Check
import all CoreK.Semantics
import all CoreE.Syntax
import all CoreE.Semantics
import all CoreE.Lower
import all CoreE.Trace

public section

namespace CoreE
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {ks : CoreK.State} {tr : List Event}
  {evs : List EV} {as : List Atom} {wit : Nat → Wit} {o : Op} {ce : Contract} {l : Loc}
  {blk : Block} {tail : List CoreK.Frame} {vals : List Value}

/-! ## What a call enters -/

/-- What a call by contract `g` needs of the entry that it enters, whose contract
is `f`: inputs of which the same ones carry a holding, no context but where `g` has
one, and every context that `g` accepts. -/
private structure Takes (p : Program) (g f : Contract) : Prop where
  size : f.inputs.size = g.inputs.size
  own : p.ownPos f.inputs = p.ownPos g.inputs
  ctx : ∀ (j : Nat) (t : TyId), f.inputs[j]? = some t → p.kindOf t = .ctx → g.inputs[j]? = some t
  ctxs : ∀ x ∈ g.ctxs, x ∈ f.ctxs

/-- An entry called by its name has the contract that the call goes by. One that a
slot leads to stands in for the slot's, as Σ sees to. -/
private theorem entered_ok (hsig : checkSigma cx.sig = .ok ()) (hce : cx.p.callOf o = some ce)
    (closed : ce.typeParams.isEmpty = true) {i : Nat} (hi : cx.p.entered vals o = some i) :
    ∃ fe f, cx.p.entries[i]? = some fe ∧ cx.sig.contractOf fe.name = some f ∧ Takes cx.sig ce f ∧ Returns ce f := by
  cases o with
  | direct f =>
    obtain ⟨fe, hfe, hcon⟩ := Option.bind_eq_some_iff.mp hce
    cases hi
    exact ⟨fe, ce, hfe, hcon, ⟨rfl, rfl, fun _ _ h _ => h, fun _ h => h⟩, ⟨rfl, fun x h => ⟨x, h, rfl⟩⟩⟩
  | via k =>
    obtain ⟨hget, hslot⟩ := Option.filter_eq_some_iff.mp hce
    simp only [EProgram.entered, hce, Option.bind_some] at hi
    obtain ⟨n, hn, hi⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨hlt, hname, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    obtain ⟨f, hf, S⟩ := (sigma_facts hsig).selected hget hslot closed hn
    refine ⟨cx.p.entries[i], f, Array.getElem?_eq_getElem hlt, ?_, ⟨S.size, S.own, ?_, S.ctxs⟩, ⟨S.outputs, S.exits⟩⟩
    · rw [beq_iff_eq.mp hname]; exact hf
    · intro j t ht hk
      by_cases h1 : j = 1
      · subst h1
        exact absurd (by rw [ht]; exact hk) S.receiver
      · exact (S.inputs j h1).symm.trans ht
  | _ => cases hi

/-- The lowered entries stand in the order of the program's, under the same names. -/
private theorem same_index (H : StackSetting cx.p es wit) (n : String) :
    es.findIdx? (·.name == n) = cx.p.entries.findIdx? (·.name == n) := by
  have names : es.map (·.name) = cx.p.entries.map (·.name) := by
    apply Array.ext (by simp [H.size])
    intro i h1 h2
    obtain ⟨_, he, _, hk, low⟩ := H.wit i (by simpa using h2)
    simp only [Array.getElem_map]
    rw [(Array.getElem?_eq_some_iff.mp hk).choose_spec, low.name, he]
  have := congrArg (Array.findIdx? (· == n)) names
  simpa only [Array.findIdx?_map, Function.comp_def] using this

private theorem selects_entries (sig : Program) (es : Array Entry) (g : Contract) (vs : List Value) :
    ({ sig with entries := es } : Program).selects g vs = sig.selects g vs := by
  simp only [Program.selects, Program.dispatchTo, Program.rowsOf, chain_entries]

/-- Core-K's call goes by the contract that Core-E's does, and enters the same entry. -/
private theorem call_edge (H : StackSetting cx.p es wit) (hce : cx.p.callOf o = some ce)
    (ha : evalAtoms fr.env as = some vals) {arms : List Arm}
    (hed : (fr.blk (kprog cx es)).edge = .call (calleeOf o ce) as.toArray l arms.toArray) (inp : Input) :
    execEdge (kprog cx es) ks fr tail inp =
      execCall (kprog cx es) ks fr tail as.toArray ce vals (cx.p.entered vals o) := by
  cases o with
  | direct f =>
    obtain ⟨fe, hfe, hcon⟩ := Option.bind_eq_some_iff.mp hce
    obtain ⟨hid, hget⟩ := Array.getElem?_eq_some_iff.mp hfe
    obtain ⟨_, he, _, hke, low⟩ := H.wit f.toNat hid
    have hkc : (kprog cx es).contractOf (wit f.toNat).ke.name = some ce := by
      rw [low.name, he, hget]; exact hcon
    simp [execEdge, hed, calleeOf, opRef, hke, hkc, ha, EProgram.entered]
  | via k =>
    obtain ⟨hget, -⟩ := Option.filter_eq_some_iff.mp hce
    have index : (kprog cx es).entryId = fun n => cx.p.entries.findIdx? (·.name == n) := funext (same_index H)
    simp [execEdge, hed, calleeOf, opRef, hget, ha, EProgram.entered, hce, selects_entries, index, LCx.sig]
  | _ => cases hce

/-! ## The call -/

private theorem suspend (A : Agrees cx ke T W eid σ st c fr vs) {rest : List (Nat × VarId)}
    (hc : c.ctl = .exec o l as) (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as)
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

/-- Each context argument reads the caller's context variable. The callee
accepts every context in which the caller runs. -/
private theorem callee_start {fe : EEntry} {f : Contract} {i : Nat}
    (A : Agrees cx ke T W eid σ st c fr vs) (hw : WitOk cx.p es wit)
    (he : cx.p.entries[i]? = some fe) (hc : cx.sig.contractOf fe.name = some f) (I : Takes cx.sig ce f)
    (ha : evalAtoms fr.env as = some vals) (hlen : as.length = ce.inputs.size)
    (hall : cx.c.ctxs.all (ce.ctxs.contains ·) = true)
    (hctx : ∀ at_ ∈ as.zip ce.inputs.toList, cx.sig.kindOf at_.2 = .ctx →
      ∃ cv, c.ctxVar = some cv ∧ at_.1 = .var cv) :
    let w := wit i
    i < cx.p.entries.size ∧
    SimRel w.cx w.ke w.T w.W i (startE cx.p fe vals st.store, tr)
      (⟨[enter (kprog cx es) i vals (pickTokens vals (cx.sig.ownPos ce.inputs))], st.store, .run⟩, tr) := by
  obtain ⟨hid, hfe⟩ := Array.getElem?_eq_some_iff.mp he
  obtain ⟨_, hwf, hwc, hke, low⟩ := hw i hid
  rw [hfe] at hwf hwc
  have hce := Option.some.inj (hwc.symm.trans hc)
  have hname := low.name.trans (congrArg EEntry.name hwf)
  have htys := low.head.1
  rw [hwf, hce] at htys
  have hsize : fe.params.length = ce.inputs.size := by
    rw [← I.size, ← Array.length_toList, ← htys, List.length_map]
  have hent : cx.p.entry i = fe := by simp [EProgram.entry, he]
  obtain ⟨hv, hget⟩ := evalAtoms_spec ha
  have hlen' : vals.length = (cx.p.entry i).params.length := by rw [hent, hv, hlen, hsize]
  have fits : CtxFits cx.p i vals := by
    intro d hd
    rw [hent] at hd ⊢
    have := Option.some.inj (hd.symm.trans hc)
    subst d
    intro pv hpv hk
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hpv
    rw [List.length_zip] at hj
    rw [List.getElem_zip] at hk ⊢
    have hjp : j < fe.params.length := by omega
    have hja : j < as.length := by omega
    have own : f.inputs[j]? = some fe.params[j].2 := by
      rw [← Array.getElem?_toList, ← htys, List.getElem?_map, List.getElem?_eq_getElem hjp]; rfl
    have hm : (as[j], fe.params[j].2) ∈ as.zip ce.inputs.toList :=
      List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
        ⟨List.getElem?_eq_getElem hja, by rw [Array.getElem?_toList]; exact I.ctx j _ own hk⟩)
    obtain ⟨cv, hcv, heq⟩ := hctx _ hm hk
    obtain ⟨_, k, n, _, hval, hmem⟩ := A.runCtx cv hcv
    have hread := hget j hja (by omega)
    rw [show as[j] = .var cv from heq, hval] at hread
    exact ⟨k, n, (Option.some.inj hread).symm, I.ctxs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hall _ hmem))⟩
  have R := (start_rel cx.p es wit i vals st.store hw hid hlen' fits).2.1
  have hkc : (kprog cx es).contractOf ((kprog cx es).entry i).name = some f := by
    simp only [Program.entry, kprog, hke, Option.getD_some, hname]
    exact hc
  change SimRel _ _ _ _ i (startE cx.p (cx.p.entry i) vals st.store, [])
    (start (kprog cx es) i vals st.store, []) at R
  rw [hent] at R
  simp only [start, hkc, Option.getD_some, show (kprog cx es).ownPos = cx.sig.ownPos from
    ownPos_entries cx.sig es, I.own] at R
  exact ⟨hid, rfl, rfl, rfl, R.2.2.2⟩

private theorem impl_call {ss : List Stmt} {ed : Edge}
    (hi : OpImpl cx ke T W c [] ss ed) (hc : c.ctl = .exec o l as) (call : o.calls = true) :
    ss = [] ∧ ∃ ce rest arms, ed = .call (calleeOf o ce) as.toArray l arms ∧
      cx.p.callOf o = some ce ∧ ce.typeParams.isEmpty = true ∧
      cx.c.ctxs.all (ce.ctxs.contains ·) = true ∧
      (∀ at_ ∈ as.zip ce.inputs.toList, cx.sig.kindOf at_.2 = .ctx →
        ∃ cv, c.ctxVar = some cv ∧ at_.1 = .var cv) ∧
      takeS c.held as (cx.sig.ownPos ce.inputs).toList = some rest ∧ as.length = ce.inputs.size := by
  cases o <;> cases call <;> cases hi with
  | call he hce closed hall hctx ht _ _ hlen =>
    rw [hc] at he
    cases he
    exact ⟨rfl, _, _, _, rfl, hce, closed, hall, hctx, ht, hlen⟩
  | _ => simp_all

private def Callers (p : EProgram) (wit : Nat → Wit) (u : Run) (tail : List CoreK.Frame) : Prop :=
  LRel (fun (cl : Caller × Nat) fr => cl.1.entry < p.entries.size ∧
    CallerMatch (wit cl.1.entry) cl.1.entry cl.2 cl.1.st fr)
    (u.calls.zip (u.entry :: u.calls.map (·.entry))) tail

/-- At the call edge the old top becomes the first suspended caller.
The entry paired with each older caller stays the same. -/
private theorem call_step {w : Wit} {u : Run} (H : StackSetting w.cx.p es wit)
    (hid : u.entry < w.cx.p.entries.size) (hcur : wit u.entry = w)
    (prev : Callers w.cx.p wit u tail)
    (A : Agrees w.cx w.ke w.T w.W u.entry σ u.top c fr vs)
    (he : u.top.ctl = .exec o evs) (call : o.calls = true) (hc : c.ctl = .exec o l as)
    (hv : LRel (VAgree (Match.ctx σ u.top c fr)) evs as)
    (hb : w.ke.blocks[fr.block]? = some blk)
    (hi : OpImpl w.cx w.ke w.T w.W c [] (blk.stmts.toList.drop fr.pc) blk.edge)
    (hp : failedPre w.cx.p u.top o evs = none)
    (hs : ks.stack = fr :: tail) (hrun : u.top.status = .run) (hr : ks.status = .run)
    (hstore : u.top.store = ks.store) (F : Fair (kprog w.cx es) h (ks, tr)) :
    SimRelP w.cx.p wit (callE w.cx.p u o evs, tr) (tK (kprog w.cx es) h (ks, tr)) := by
  obtain ⟨hss, ce, rest, arms, hed, hce, closed, hall, hctx, ht, hlen⟩ := impl_call hi hc call
  have ha : evalAtoms fr.env as = some (evs.map EV.v) := evalAtoms_of_lrel hv
  have hke := (H.wit u.entry hid).2.2.2.1
  rw [hcur] at hke
  have hblk : fr.blk (kprog w.cx es) = blk := by
    simp [CoreK.Frame.blk, Program.entry, A.entry, hke, hb]
  have hn : ¬ fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp hss
  have hstep (inp : Input) : CoreK.step (kprog w.cx es) ks inp =
      execCall (kprog w.cx es) ks fr tail as.toArray ce (evs.map EV.v) (w.cx.p.entered (evs.map EV.v) o) := by
    simp only [CoreK.step, hr, hs, hblk, hn, dite_false]
    exact call_edge (arms := arms.toList) H hce ha (by rw [hblk, hed]) inp
  have hpre : ((kprog w.cx es).callPresOf ce).all
      (·.holds (kprog w.cx es) ks.store (evs.map EV.v)) = true := by
    change (w.cx.p.sigma.callPresOf ce).all (·.holds w.cx.p.sigma ks.store (evs.map EV.v)) = true
    rw [← hstore]
    cases o <;> cases call <;> simpa [failedPre, hce] using hp
  -- Core-K never finds a slot open, and Core-E looks up the same.
  obtain ⟨i, hto⟩ : ∃ i, w.cx.p.entered (evs.map EV.v) o = some i := by
    cases e : w.cx.p.entered (evs.map EV.v) o with
    | some i => exact ⟨i, rfl⟩
    | none =>
      refine absurd ?_ (F.step.not_stuck .noEntry)
      rw [tK_run hr, hstep, e]
      simp [execCall, hpre, CoreK.State.stuck]
  obtain ⟨fe, f, hfe, hcon, I, R⟩ := entered_ok H.sigma hce closed hto
  obtain ⟨hfid, startRel⟩ := callee_start (tr := tr) A H.wit hfe hcon I ha hlen hall hctx
  obtain ⟨heldE, heldK, htake, herase, hperm, A'⟩ := suspend A hc hv ht
  have hent : w.cx.p.entry i = fe := by simp [EProgram.entry, hfe]
  have caller : CallerMatch w u.entry i { u.top with held := heldE, loans := [] }
      { fr with held := heldK, loans := [] } := by
    refine ⟨hrun, o, evs, c, l, as, ce, rest, blk, σ, vs, he, call, hc, hce, ?_, ht, hb, hi, A'⟩
    rw [hent, contract, show w.cx.p.sigma.contractOf fe.name = some f from hcon]
    exact R
  rw [← hcur] at caller
  let callee := enter (kprog w.cx es) i (evs.map EV.v)
    (pickTokens (evs.map EV.v) (w.cx.sig.ownPos ce.inputs))
  have own : (kprog w.cx es).ownPos = w.cx.sig.ownPos := ownPos_entries w.cx.sig es
  -- What the call lends somebody holds, on both sides.
  have dead : ({ fr with held := heldK } : CoreK.Frame).lends false as.toArray (evs.map EV.v)
      ((List.range as.length).filter fun j => (kprog w.cx es).isBorrow (ce.inputs[j]?.getD noRef)) = true :=
    F.guard hr fun hg inp => by
      rw [hstep, hto]
      simp [execCall, hpre, own, herase, hg, CoreK.State.stuck]
  have lends := lends_of (st := { u.top with held := heldE }) (fr := { fr with held := heldK }) A.lent A.loans hperm hv dead
  have borrow : (kprog w.cx es).isBorrow = w.cx.p.sigma.isBorrow := by
    funext t; simp only [Program.isBorrow, kindOf_entries]; rfl
  rw [borrow, ← hv.length_eq] at lends
  have hK : tK (kprog w.cx es) h (ks, tr) =
      ({ ks with stack := callee :: { fr with held := heldK, loans := [] } :: tail }, tr) := by
    rw [tK_quiet hr (by simp [eventK, hr, hs, hblk, hn, hed]) (by simp [waitsK, hr, hs, hblk, hn, hed]), hstep, hto]
    simp [execCall, hpre, own, herase, dead, callee]
  rw [hK]
  change takeAt u.top.held evs (w.cx.p.sigma.ownPos ce.inputs).toList = some heldE at htake
  simp only [callE, hce, hto, hent, htake, lends, Bool.not_true, Bool.false_eq_true, ite_false]
  refine ⟨hfid, ?_, fun _ => .cons ⟨hid, caller⟩ prev⟩
  simp only [List.take_succ_cons, List.take_zero, hr, ← hstore]
  exact startRel

private theorem tP_call {p : EProgram} {u : Run} (hrun : u.top.status = .run)
    (he : u.top.ctl = .exec o evs) (call : o.calls = true) :
    tP p h (u, tr) = (stepP p u (h tr), tr) := by
  cases o <;> cases call <;> simp [tP, tstep, traced, hrun, eventE, waitsE, he]

/-- A call. -/
theorem step_call :
    ∀ (p : EProgram) (es : Array Entry) (wit : Nat → Wit) (h : THost) (x : Run × List Event)
      (y : CoreK.State × List Event),
      StackSetting p es wit → SimRelP p wit x y → Fair { p.sigma with entries := es } h y → x.1.top.status = .run →
      (∃ o args, x.1.top.ctl = .exec o args ∧ o.calls = true) → SimOneP p es wit h x y := by
  rintro p es wit h ⟨u, tr⟩ ⟨s, tr'⟩ H ⟨hid, ⟨htr, hst, hstore, hm⟩, prev⟩ F hrun ⟨o, args, he, call⟩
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
  have hs : s = { s with stack := fr :: tail } := by
    have eq := List.take_append_drop 1 s.stack
    rw [htop] at eq
    exact congrArg (fun k => ({ s with stack := k } : CoreK.State)) eq.symm
  have hr : s.status = .run := hst.symm.trans hrun
  obtain ⟨l, as, hc, hv⟩ : ∃ l as, c.ctl = .exec o l as ∧
      LRel (VAgree (Match.ctx σ u.top c fr)) args as := by
    have rel := M.ctl
    rw [he] at rel
    cases e : c.ctl <;> rw [e] at rel <;> simp [CtlRel] at rel
    obtain ⟨rfl, hv⟩ := rel
    exact ⟨_, _, rfl, hv⟩
  obtain ⟨blk, hb, hi⟩ := codeAt_first M.code (by simp [hc]) (by
    intro r l' as' e
    rw [hc] at e
    cases e
    cases call)
  have hop := impl_exec hi hc
  obtain ⟨ce, hce⟩ : ∃ ce, w.cx.p.callOf o = some ce := by
    cases e : w.cx.p.callOf o with
    | some ce => exact ⟨ce, rfl⟩
    | none =>
      have no : opChecks w.cx o as = [] := by cases o <;> cases call <;> simp [opChecks, e]
      rw [no] at hop
      obtain ⟨_, _, _, _, _, h, _⟩ := impl_call hop hc call
      exact absurd (e.symm.trans h) (by simp)
  let pres := w.cx.p.sigma.callPresOf ce
  have checks : opChecks w.cx o as = checksFor as pres := by
    cases o <;> cases call <;> simp [opChecks, checksFor, hce, pres, LCx.sig]
  have fails : failedPre w.cx.p u.top o args = firstFailure w.cx u.top args pres := by
    cases o <;> cases call <;> simp [failedPre, firstFailure, hce, pres, LCx.sig]
  rw [checks] at hop
  rw [hs] at F ⊢
  obtain ⟨n, f, hn, quiet, A, hv', -, out⟩ := run_checks low hke hc (by simpa only [he, Ctl.evs] using M.ctlTags)
    hstore hr pres M.toAgrees hv hb hop F
  have shown : ∀ i ≤ n, obsY (iter (tK (kprog w.cx es) h) i ({ s with stack := fr :: tail }, tr)) =
      obsY ({ s with stack := fr :: tail }, tr) :=
    fun i hi => (quiet i hi).1.trans (quiet 0 (Nat.zero_le _)).1.symm
  right
  rw [tP_call hrun he call, show { w.cx.p.sigma with entries := es } = kprog w.cx es from rfl]
  simp only [stepP, State.call?, hrun, he, call, ite_true]
  rw [fails]
  split at out <;> rename_i hfind <;> rw [hfind]
  · obtain ⟨b, hb', hi'⟩ := out
    refine ⟨n, ?_, fun i hi => .inl (shown i hi)⟩
    rw [Nat.add_comm n 1, iter_add, hn]
    exact call_step H hid hw callers A he call hc hv' hb' hi' (fails.trans hfind) rfl hrun hr hstore (hn ▸ F.later n)
  · rename_i pr
    obtain ⟨r, hpos, hfail, hpc, hwf⟩ := out
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨m, ?_, fun i hi => .inl (shown i (by omega))⟩
    rw [hn]
    simp only [raise, hfail]
    refine ⟨hid, ⟨rfl, hst, hstore, fun _ => ⟨c.failing r l, f, rfl, .inl ⟨σ, vs, ?_⟩⟩⟩, fun _ => callers⟩
    simp only [hw]
    exact A.failing hc (.inl (at_target low hwf hpc))

end CoreE
