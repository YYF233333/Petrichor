/-
Theorem 2, step 3: a request. Core-K checks the request's precondition,
asks the host and takes the arm of its reply.
-/
module

public import CoreE.Proof.Checks
public import CoreE.Proof.Reply
import all CoreK.Check
import all CoreK.Semantics
import all CoreE.Semantics
import all CoreE.Lower
import all CoreE.Trace

public section

namespace CoreE
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {tr : List Event}
  {evs : List EV} {as : List Atom}
  {blk : Block} {ps : List VarId} {vals : List Value} {y : Reply} {rq : Request}
  {r : UInt32} {l : Loc} {store : Store}

/-! ## Taking the operands -/

private theorem after_take (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec (.ask r) l as)
    {rem : List HoldE} {rest : List (Nat × VarId)} {ids : List Value}
    (sub : rem.Sublist st.held) (rel : LRel (HoldRel σ) rem rest)
    (hp : ids.Perm (rem.flatMap (·.val.tokens))) (s : Store) :
    Agrees cx ke T W eid σ { st with held := rem, store := s } { c with ctl := .ret [], held := rest }
      { fr with held := ids } vs ∧
    ∀ z ∈ ({ c with ctl := .ret [], held := rest } : Cfg).live, z ∈ c.live := by
  have keep : Keeps (Match.ctx σ st c fr) ⟨σ, rem, rest, st.env, fr.env⟩ c.live st.tags vs := by
    refine ⟨?_, fun _ _ => rfl, fun x _ ev he t ht => A.envTags x.toNat ev t he ht⟩
    intro ev a _ _ hv
    refine ⟨hv.1, fun t ht hm => hv.2.1 t ht ?_, fun x hx hm => ?_, hv.2.3⟩
    · obtain ⟨b, hb, e⟩ := List.any_eq_true.mp hm
      exact List.any_eq_true.mpr ⟨b, sub.subset hb, e⟩
    · obtain ⟨b, hb, rfl⟩ := LRel.any_var rel hm
      have hmem := LRel.any_tag (t := b.tag) A.held (List.any_eq_true.mpr ⟨b, sub.subset hb, by simp⟩)
      obtain ⟨t, ht, he, ht'⟩ := hv.2.2 _ hx hmem
      obtain ⟨b', hb', rfl⟩ : ∃ b' ∈ st.held, b'.tag = t := by simpa [Match.ctx] using ht'
      have et := A.distinct b' hb' b (sub.subset hb) he
      exact ⟨_, ht, he, List.any_eq_true.mpr ⟨b, hb, by simp [et]⟩⟩
  have hk := A.kont
  simp only [KontOk, hc] at hk
  obtain ⟨vf, hvf, kr⟩ := hk
  refine ⟨{ A with
    agree := Agree.keep keep A.agree (fun _ hv => hv) (fun _ _ _ ha => mem_live_gam ha)
    held := rel
    distinct := fun _ ha _ hb => A.distinct _ (sub.subset ha) _ (sub.subset hb)
    unique := A.unique.sublist (sub.map _)
    vals := fun _ ha => A.vals _ (sub.subset ha)
    ledger := hp
    tags := fun _ ha => A.tags _ (sub.subset ha)
    kont := ⟨vf, hvf, KontRel.keep keep kr (fun _ hm => mem_live_sk hm) hvf A.kontTags⟩ }, ?_⟩
  have sub' : (rest.map Prod.snd).Sublist (c.held.map Prod.snd) := by
    rw [← LRel.vars rel, ← LRel.vars A.held]
    exact (sub.map _).map _
  simp only [Cfg.live, List.mem_eraseDups, List.mem_append, SCtl.vars, atomVars, List.filterMap_nil,
    List.not_mem_nil, or_false]
  rintro z (((hz | hz) | hz) | hz)
  · exact .inl (.inl (.inl (.inl hz)))
  · exact .inl (.inl (.inl (.inr (sub'.subset hz))))
  · exact .inl (.inl (.inr hz))
  · exact .inl (.inr hz)

/-! ## Selecting an arm and binding the reply -/

private theorem tags_nodup {xs : List String} (h : firstDup xs = none) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    rw [firstDup] at h
    split at h
    · contradiction
    · rename_i hn
      exact List.nodup_cons.mpr ⟨by simpa using hn, ih h⟩

/-- A fault or stop has exactly one payload position and cannot give a holding. -/
private theorem reply_facts {p : Program} {idx : Nat} (hs : checkSigma p = .ok ())
    (hr : p.requests[r.toNat]? = some rq) (hy : rq.replies[idx]? = some y) :
    (rq.replies.toList.map Reply.tag).Nodup ∧
    (y.kind ≠ .normal → y.payload.size = 1 ∧ p.ownPos y.payload = #[]) := by
  have ⟨keys, marks⟩ := And.intro (sigma_rows hs).keys (sigma_rows hs).marks
  have hr' := (Array.getElem?_eq_some_iff.mp hr).choose
  have hi := (Array.getElem?_eq_some_iff.mp hy).choose
  constructor
  · simp only [checkKeys, Except.bind_unit_ok] at keys
    obtain ⟨_, _, _, _, _, _, _, _, _, _, reqs, _⟩ := keys
    have ht := forIdx_ok reqs _ hr'
    simp only [hr, Option.getD_some, reqKeys] at ht
    apply tags_nodup
    split at ht
    · contradiction
    · assumption
  · intro hk
    have hm := forIdx_ok marks _ hr'
    simp only [hr, Option.getD_some, Except.bind_unit_ok] at hm
    have hw := forIdx_ok hm.1 _ hi
    simp only [hy, Option.getD_some, req_ok] at hw
    have h : ∃ k, (k = Kind.fault ∨ k = Kind.reason) ∧ y.payload.map p.kindOf = #[k] := by
      cases e : y.kind with
      | normal => contradiction
      | fault => exact ⟨_, .inl rfl, by simpa [e] using hw⟩
      | stop => exact ⟨_, .inr rfl, by simpa [e] using hw⟩
    obtain ⟨k, hk', he⟩ := h
    have hsize : y.payload.size = 1 := by simpa using congrArg Array.size he
    have h0 : p.kindOf (y.payload[0]?.getD noRef) = k := by
      have e := congrArg (fun a => a[0]?) he
      simpa [Array.getElem?_eq_getElem (show 0 < y.payload.size by omega)] using e
    have ho : p.owns (y.payload[0]?.getD noRef) = false := by
      rw [owns_of_no_parts (by rw [h0]; rcases hk' with rfl | rfl <;> rfl), Program.ownLeaf, h0]
      rcases hk' with rfl | rfl <;> rfl
    refine ⟨hsize, ?_⟩
    simp [Program.ownPos, hsize, List.range_succ]
    simpa [Array.getElem?_eq_getElem (show 0 < y.payload.size by omega)] using ho

private theorem find_reply {arms : List Arm} {ys : List Reply} {R : Arm → Reply → Prop}
    (hn : (ys.map Reply.tag).Nodup) (hl : arms.length = ys.length)
    (ht : ∀ ay ∈ arms.zip ys, ay.1.tag = ay.2.tag ∧ R ay.1 ay.2) (hy : y ∈ ys) :
    ∃ arm ∈ arms, findArm arms.toArray y.tag = some arm ∧ R arm y := by
  simp only [findArm, List.find?_toArray]
  induction ys generalizing arms with
  | nil => contradiction
  | cons a ys ih =>
    cases arms with
    | nil => simp at hl
    | cons b arms =>
      obtain ⟨hb, h⟩ := ht (b, a) (List.mem_cons_self ..)
      change b.tag = a.tag at hb
      rw [List.find?_cons]
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨b, List.mem_cons_self .., by simp [hb], h⟩
      · obtain ⟨hnot, hn⟩ := List.nodup_cons.mp hn
        have hne : a.tag ≠ y.tag := fun e => hnot (List.mem_map.mpr ⟨y, hy, e.symm⟩)
        obtain ⟨arm, hm, hf, hr⟩ := ih hn (by simpa using hl)
          (fun ay hmem => ht ay (List.mem_cons_of_mem _ hmem)) hy
        exact ⟨arm, List.mem_cons_of_mem _ hm, by simpa [hb, beq_eq_false_iff_ne.mpr hne] using hf, hr⟩

/-! ## Exits and the stop self-check -/

/-! ## The request edge -/

-- Computing ownership follows base classes. Changing the entries leaves

variable {arms : List Arm} {rem : List HoldE} {rest : List (Nat × VarId)} {ids : List Value}

private def ReplyArms (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg)
    (c : Cfg) (as : List Atom) (rq : Request) (rest : List (Nat × VarId)) (arms : List Arm) : Prop :=
  arms.length = rq.replies.size ∧
  ∀ ay ∈ arms.zip rq.replies.toList, ArmTo ke T W c.live ay.1 ay.2.tag ay.2.payload.toList
    (replyCfg cx { c.passed with gam := forget c.passed.gam (movedVars c.held (picks as.toArray rq.take)) } rest ay.2)

private theorem op_ask {ss : List Stmt} {ed : Edge} (hi : OpImpl cx ke T W c [] ss ed)
    (hc : c.ctl = .exec (.ask r) l as) :
    ss = [] ∧ ∃ rq rest arms, cx.sig.requests[r.toNat]? = some rq ∧ takeS c.held as rq.take.toList = some rest ∧
      ReplyArms cx ke T W c as rq rest arms ∧ ed = .ask (opRef rq.name r rq.targs) as.toArray l arms.toArray := by
  cases hi with
  | ask he hr ht hl ha _ =>
    rw [hc] at he
    cases he
    exact ⟨rfl, _, _, _, hr, ht, ⟨hl, ha⟩, rfl⟩
  | _ => simp_all [EProgram.callOf]

private theorem answered (S : Setting cx ke T W eid es) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = .run) (hc : c.ctl = .exec (.ask r) l as) (hb : ke.blocks[fr.block]? = some blk)
    (hed : blk.edge = .ask (opRef rq.name r rq.targs) as.toArray l arms.toArray)
    (hr : cx.sig.requests[r.toNat]? = some rq) (ha : ReplyArms cx ke T W c as rq rest arms)
    (ht : takeAt st.held evs rq.take.toList = some rem) (sub : rem.Sublist st.held)
    (rel : LRel (HoldRel σ) rem rest) (hp : ids.Perm (rem.flatMap (·.val.tokens)))
    (lends : ({ st with held := rem } : State).lends (!rq.yields) evs (rq.borrows.toList.map (·.toNat)) = true)
    {idx : Nat} (hy : rq.replies[idx]? = some y) (hlen : vals.length = y.payload.size) :
    ∃ arm f, findArm arms.toArray y.tag = some arm ∧
      takeArm (kprog cx es) { fr with held := ids, lent := fr.lent ++ (kprog cx es).lentTokens y.payload.toList vals
                                      loans := [] } arm vals
        (pickTokens vals ((kprog cx es).ownPos y.payload)) = .ok f ∧
      SimRelSoon cx ke T W eid es h (execE cx.p cx.e st (.reply idx vals store) (.ask r) evs, tr)
        (single f store tr) := by
  obtain ⟨hn, hkind⟩ := reply_facts S.sigma hr hy
  -- What the request read of slots counts no more, and what it gives as an `Unowned` does.
  replace A : Agrees cx ke T W eid σ
      { st with lent := st.lent ++ cx.p.sigma.lentTokens y.payload.toList vals, loans := [] } c
      { fr with lent := fr.lent ++ (kprog cx es).lentTokens y.payload.toList vals, loans := [] } vs :=
    { A with lent := by simp only [lentTokens_entries, A.lent]; rfl, loans := rfl }
  let retired := movedVars c.held (picks as.toArray rq.take)
  let cb := replyCfg cx { c.passed with gam := forget c.passed.gam retired } rest
  obtain ⟨arm, hm, hfind, harm⟩ := find_reply
    (R := fun a y => ArmTo ke T W c.live a y.tag y.payload.toList (cb y))
    (arms := arms) hn (by simpa using ha.1)
    (fun ay hay => by
      have h := ha.2 ay hay
      exact ⟨by obtain ⟨_, _, tag, _⟩ := h; exact tag, h⟩)
    (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hy))
  obtain ⟨fparams, f, htake, hpc, hw, Af, he, hnd, hf, hty⟩ := reply_arm S A (by simp [hc]) hb
    (by simp [hed, Edge.armBinds]; exact ⟨arm, hm, rfl⟩)
    (by simp [hed, Edge.targets]; exact ⟨arm, hm, rfl⟩)
    harm hlen ids (pickTokens vals (cx.sig.ownPos y.payload))
  rw [ownPos_entries]
  refine ⟨arm, _, hfind, htake, ?_⟩
  obtain ⟨At, live⟩ := after_take Af hc sub rel hp store
  replace At := At.passed
  replace live := fun z hz => live z (passed_live hz)
  have hr' : cx.p.sigma.requests[r.toNat]? = some rq := hr
  simp only [execE, hr', ht, lends, hy, Bool.not_true, Bool.false_eq_true, ite_false]
  cases hk : y.kind with
  | normal =>
    obtain ⟨σ', Ag, hv, tags⟩ := acquire_agrees At rfl he hnd
      (fun z hz hm => hf z hz (live z hm)) hlen hty retired
    simp only [cb, replyCfg, hk] at hw
    exact checked_soon S Ag rfl hs hv tags hpc hw
  | fault | stop =>
    obtain ⟨hsz, hno⟩ := hkind (by simp [hk])
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp (hlen.trans hsz)
    simp only [cb, replyCfg, hk] at hw
    simp only [hno, pickTokens, Array.toList_empty, List.flatMap_nil, List.append_nil]
    exact Or.inl (exit_all S At hs rfl rfl (by simp) he hpc hw)

private theorem ask_step (S : Setting cx ke T W eid es)
    (F : Fair (kprog cx es) h (single fr st.store tr)) (M : Match cx ke T W eid σ st c fr vs)
    (hs : st.status = .run) (he : st.ctl = .exec (.ask r) evs) (hc : c.ctl = .exec (.ask r) l as)
    (hb : ke.blocks[fr.block]? = some blk)
    (hi : OpImpl cx ke T W c [] (blk.stmts.toList.drop fr.pc) blk.edge)
    (hpre : failedPre cx.p st (.ask r) evs = none) :
    Follows cx ke T W eid es h (tE cx.p cx.e h (st, tr)) (single fr st.store tr) := by
  obtain ⟨hss, rq, rest, arms, hr, ht, ha, hed⟩ := op_ask hi hc
  have hv := M.ctl
  rw [he, hc] at hv
  have hag : LRel (VAgree (Match.ctx σ st c fr)) evs as := hv.2
  have hvals : evalAtoms fr.env as = some (evs.map EV.v) := evalAtoms_of_lrel hag
  obtain ⟨rem, htE, sub, rel, _, hp⟩ := take_results M.toAgrees hag (List.Sublist.refl _) M.held ht
  obtain ⟨ids, htK, perm⟩ := eraseAll_perm (l := pickTokens (evs.map EV.v) rq.take) (M.ledger.trans hp)
  have hrE : cx.p.sigma.requests[r.toNat]? = some rq := hr
  have hall : rq.pres.all (·.holds (kprog cx es) st.store (evs.map EV.v)) = true := by
    change rq.pres.all (·.holds cx.p.sigma st.store (evs.map EV.v)) = true
    simpa [failedPre, hrE] using hpre
  have hblk : fr.blk (kprog cx es) = blk := by
    simp [CoreK.Frame.blk, Program.entry, M.entry, S.entry, hb]
  have hpc : ¬fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp hss
  have hdead : ({ fr with held := ids } : CoreK.Frame).lends (!rq.yields) as.toArray (evs.map EV.v)
      (rq.borrows.toList.map (·.toNat)) = true := F.guard rfl fun hg inp => by
    simp [step, single, hblk, hpc, execEdge, hed, opRef, hvals, show (kprog cx es).requests[r.toNat]? = some rq from hr,
      hall, htK, hg, CoreK.State.stuck]
  have lends := lends_of (st := { st with held := rem }) (fr := { fr with held := ids }) M.lent M.loans perm hag hdead
  have hev : eventK (kprog cx es) (single fr st.store tr).1 = some (.ask r (evs.map EV.v)) := by
    simp [single, eventK, hblk, hpc, hed, hvals, opRef]
  have hw : waitsK (kprog cx es) (single fr st.store tr).1 = true := by
    simp [single, waitsK, hblk, hpc, hed]
  let pending := tr ++ [Event.ask r (evs.map EV.v)]
  apply Follows.soon rfl
  suffices both : ∀ tr', SimRelSoon cx ke T W eid es h (execE cx.p cx.e st (h pending) (.ask r) evs, tr')
      (execEdge (kprog cx es) (single fr st.store tr).1 fr [] (h pending), tr') by
    have hstep (inp : Input) : step (kprog cx es) (single fr st.store tr).1 inp =
        execEdge (kprog cx es) (single fr st.store tr).1 fr [] inp := by simp [step, single, hblk, hpc]
    have hrun : (single fr st.store tr).1.status = .run := rfl
    simp [tE, tK, tstep, traced, hs, hrun, he, eventE, waitsE, hev, hw, hstep, stepE, hpre]
    exact both _
  intro tr'
  have host := F.reply hblk hpc hed hr hvals
  rw [show tr ++ [Event.ask (opRef rq.name r rq.targs).ref (evs.map EV.v)] = pending from rfl] at host
  generalize h pending = inp at host ⊢
  simp only [execEdge, hblk, hed, opRef, single, hvals, hr, hall, htK, hdead,
    Bool.not_true, Bool.false_eq_true, ite_false]
  cases inp with
  | none =>
    simp only [execE, hrE, htE, lends, Bool.not_true, Bool.false_eq_true, ite_false]
    exact Or.inl ⟨rfl, hs, rfl, fun _ => ⟨c, fr, rfl, Or.inl ⟨σ, vs, M⟩⟩⟩
  | resume | stop =>
    simp only [execE, hrE, htE, lends, Bool.not_true, Bool.false_eq_true, ite_false]
    exact Or.inl ⟨rfl, rfl, rfl, fun h => by cases h⟩
  | reply idx vals store =>
    obtain ⟨y, hy, hlen⟩ := host
    obtain ⟨arm, f, hf, htake, hrel⟩ :=
      answered (tr := tr') (store := store) S M.toAgrees hs hc hb hed hr ha htE sub rel perm lends hy hlen
    simp only [hy, hf, htake]
    exact hrel

/-- A request. -/
theorem step_ask : CaseGoal fun _ st => ∃ r args, st.ctl = .exec (.ask r) args := by
  rintro cx ke T W eid es h ⟨st, tr⟩ ⟨ks, tr'⟩ S F ⟨htr, hst, hsto, hm⟩ hs ⟨r, evs, he⟩
  simp only at htr hst hsto hm hs he
  subst tr'
  obtain ⟨c, fr, hstack, hm⟩ := hm hs
  have hks : (ks, tr) = single fr st.store tr := by
    rw [hsto, single, ← hstack, ← hs, hst]
  rw [hks] at F ⊢
  rcases hm with ⟨σ, vs, M⟩ | E
  case inr =>
    obtain ⟨_, _, _, _, _, _, hnext, _⟩ := E.next
    rw [he] at hnext
    cases hnext
  obtain ⟨l, as, hc, hv⟩ : ∃ l as, c.ctl = .exec (.ask r) l as ∧
      LRel (VAgree (Match.ctx σ st c fr)) evs as := by
    have rel := M.ctl
    rw [he] at rel
    cases e : c.ctl <;> rw [e] at rel <;> simp [CtlRel] at rel
    obtain ⟨rfl, hv⟩ := rel
    exact ⟨_, _, rfl, hv⟩
  rcases M.code with ⟨blk, hb, hi⟩ | ⟨blk, hb, hpc, wait⟩
  · have ht := M.ctlTags
    simp only [he, Ctl.evs] at ht
    let pres := (cx.sig.requests[r.toNat]?).map Request.pres |>.getD []
    have fail : failedPre cx.p st (.ask r) evs = firstFailure cx st evs pres := rfl
    refine .inr (follow_checks S hs hc ht pres M.toAgrees hv hb (impl_exec hi hc) F ?_ ?_)
    · intro pr bad
      rw [tE_quiet hs (by simp [eventE, hs, he, fail, bad]) (by simp [waitsE, hs, he, fail, bad])]
      simp [stepE, hs, he, fail, bad]
    · intro good f b here A hv' hb' hi' F'
      -- Behind a check the ask is all that its block has.
      have code : CodeAt cx ke T W st.store c f := by
        rcases here with rfl | hpc
        · exact M.code
        obtain ⟨hss, rq, _, _, hr, _⟩ := op_ask hi' hc
        have hsz := congrArg List.length hss
        refine .inr ⟨b, hb', by simpa [hpc, eq_comm] using hsz, .inl
          ⟨r, l, as, rq, evs.map EV.v, hc, hr, by rwa [hss] at hi', evalAtoms_of_lrel hv', ?_⟩⟩
        simpa [firstFailure, pres, hr] using good
      exact ask_step S F'
        { toAgrees := A
          code := code
          ctl := by rw [he, hc]; exact ⟨rfl, hv'⟩
          wellScoped := by simp [he]
          todo := by simp [he]
          ctlTags := by rw [he]; exact ht } hs he hc hb' hi' (fail.trans good)
  · rcases wait with ⟨_, _, _, rq, vals, hc', hr, hi, hev, hp⟩ | ⟨_, _, _, _, _, _, _, _, _, hc', _⟩
    · rw [hc] at hc'
      cases hc'
      have hvals : evalAtoms fr.env as = some (evs.map EV.v) := evalAtoms_of_lrel hv
      rw [hvals] at hev
      cases hev
      right
      apply ask_step S F M hs he hc hb
      · rw [List.drop_eq_nil_iff.mpr (by simp [hpc])]
        exact hi
      · simpa [failedPre, ← show cx.sig = cx.p.sigma from rfl, hr] using hp
    · rw [hc] at hc'
      cases hc'

end CoreE
