/-
Theorem 2, step 3: a request. Core-K checks the request's precondition,
asks the host and takes the arm of its reply.
-/
import CoreE.Proof.Reply

namespace CoreE
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {tr : List Event}
  {evs : List EV} {as : List Atom}
  {blk : Block} {ps : List VarId} {vals : List Value} {y : Reply} {rq : Request}
  {r : UInt32} {l : String} {store : Store}

/-! ## Taking the operands -/

private theorem after_take (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .exec (.ask r) l as)
    {rem : List HoldE} {rest : List (Nat × VarId)} {ids : List UInt64}
    (sub : rem.Sublist st.held) (rel : LRel (HoldRel σ) rem rest)
    (hp : ids.Perm (rem.flatMap (·.val.tokens))) (s : Store) :
    Agrees cx ke T W eid σ { st with held := rem, store := s } { c with ctl := .ret [], held := rest }
      { fr with held := ids } vs ∧
    ∀ z ∈ ({ c with ctl := .ret [], held := rest } : Cfg).live, z ∈ c.live := by
  have keep : Keeps (Match.ctx σ st c fr) ⟨σ, rem, rest, st.env, fr.env⟩ c.live st.tags vs := by
    refine ⟨?_, fun _ _ => rfl, fun x _ ev he t ht => A.envTags x.toNat ev t he ht⟩
    intro ev a _ _ hv
    refine ⟨hv.1, fun t ht hm => hv.2.1 t ht ?_, fun x hx hm => ?_⟩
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
  simp only [checkSigma, Except.bind_unit_ok] at hs
  obtain ⟨_, keys, _, _, _, _, _, _, marks⟩ := hs
  have hr' := (Array.getElem?_eq_some_iff.mp hr).choose
  have hi := (Array.getElem?_eq_some_iff.mp hy).choose
  constructor
  · simp only [checkKeys, Except.bind_unit_ok] at keys
    obtain ⟨_, _, _, _, _, _, _, _, reqs, _⟩ := keys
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
      rcases hk' with rfl | rfl <;> simp [Program.owns, Program.className, relClass, h0]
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

private theorem reply_arm (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .exec (.ask r) l as) (hb : ke.blocks[fr.block]? = some blk)
    {arm : Arm} {cb : List VarId → Cfg}
    (hzB : arm.binds ∈ blk.edge.armBinds.toList) (ht : arm.target ∈ blk.edge.targets.toList)
    (ha : ArmTo ke T W c.live arm y.tag y.payload.toList cb) (hlen : vals.length = y.payload.size)
    (ids acquired : List UInt64) :
    ∃ ps f, takeArm (kprog cx es) { fr with held := ids } arm vals acquired =
        .ok { f with held := ids ++ acquired } ∧
      f.pc = 0 ∧ W f.block = some (cb ps) ∧ Agrees cx ke T W eid σ st c f vs ∧
      evalAtoms f.env (ps.map .var) = some vals ∧ ps.Nodup ∧ (∀ p ∈ ps, p ∉ c.live) ∧
      (∀ yt ∈ ps.zip y.payload.toList, T yt.1 = yt.2) := by
  obtain ⟨zs, ps, _, hz, ha, hlz, hlp, hty, hzf, hpf, hzn, hpn, ⟨b, htb, hps⟩, hw⟩ := ha
  have hym (p) (hp : p ∈ ps) : (p, T p) ∈ b.params.toList := by rw [hps]; exact List.mem_map_of_mem hp
  have hzv : ∀ z ∈ zs, z.toNat < fr.env.size := by
    rw [A.envSize, ← hz]
    exact (S.lowered.binds _ _ hb).2.2 _ hzB
  have hpv : ∀ p ∈ ps, p.toNat < (Env.bind fr.env zs vals).size := by
    rw [Env.size_bind, A.envSize]
    exact fun p hp => (S.lowered.binds _ _ htb).1 _ (hym p hp)
  have hreg : ∀ todo n, c.ctl ≠ .clean todo n := by simp [hc]
  obtain ⟨Az, _⟩ := bind_fresh A hreg hzf (by
    rw [← hz]
    exact fun b0 h0 => (S.lowered.inputs _ _ _ hb h0).2.2.2 _ hzB) vals
  obtain ⟨Ap, _⟩ := bind_fresh Az hreg hpf (by
    intro b0 h0 p hp
    have hne := (S.lowered.inputs _ _ _ hb h0).1 _ ht
    exact (S.lowered.inputs _ _ _ htb h0).2.1 (fun e => hne (UInt32.toNat_inj.mp e)) _ (hym p hp)) vals
  let f := { fr with block := arm.target.block.toNat, pc := 0, env := Env.bind (Env.bind fr.env zs vals) ps vals }
  have hev := eval_bound hzn (hlz.trans (Array.length_toList.trans hlen.symm)) hzv
  refine ⟨ps, f, ?_, rfl, hw, { Ap with }, eval_bound hpn (by simpa [hlen] using hlp) hpv, hpn, hpf, hty⟩
  simp [takeArm, goto, Program.entry, A.entry, S.entry, htb, hz, ha, hev, hps, Function.comp_def, f]

/-! ## Exits and the stop self-check -/

private theorem sim_ask {x : State × List Event} {k : CoreK.State × List Event}
    (hlen : k.1.stack.length = 1)
    (step : SimRelSoon cx ke T W eid es h (tE cx.p cx.e h x) (tK (kprog cx es) h k)) :
    SimOne cx ke T W eid es h x k := by
  right
  rcases step with hr | ⟨ho, hl, hr⟩
  · refine ⟨0, hr, ?_⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact ⟨Or.inl rfl, fun _ => hlen⟩
  · refine ⟨1, hr, ?_⟩
    intro i hi
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · exact ⟨Or.inl rfl, fun _ => hlen⟩
    · exact ⟨Or.inr ho, fun _ => hl⟩

private theorem checked_reply (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret as) (hs : st.status = .run)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as) (ht : ∀ v ∈ evs, v.Below st.tags) (hpc : fr.pc = 0)
    (hw : W fr.block = some (checkedCfg cx c (.ret as) c)) :
    SimRelSoon cx ke T W eid es h (checked cx.p cx.e st (.ret evs), tr) (single st.store fr, tr) := by
  unfold checkedCfg at hw
  unfold checked
  rcases plan_cases A with ⟨hk, he⟩ | ⟨cv, s, n, hk, ⟨he, hcv⟩ | ⟨he, hcv⟩⟩
  · simp only [hk] at hw
    simp only [he, goOn]
    exact Or.inl (returned S.lowered A hc hs hv ht hpc hw)
  · simp only [hk] at hw
    simp only [he, goOn]
    exact Or.inr ⟨Prod.ext hs.symm rfl, rfl, sync_return S A hc hs hv ht hw hcv⟩
  · simp only [hk] at hw
    simp only [he]
    have kont := A.kont
    simp only [KontOk, hc] at kont
    refine Or.inl ⟨rfl, hs, rfl, fun _ =>
      ⟨{ c with ctl := .plan cv s (.ret as) }, fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
    exact { toAgrees := { A with kont := kont }
            code := Or.inl (at_target S.lowered hw hpc)
            ctl := ⟨rfl, hcv, hv⟩
            wellScoped := by intro _ e; cases e
            todo := fun _ _ h => by cases h
            ctlTags := ht }

/-! ## The request edge -/

-- Computing ownership follows base classes. Changing the entries leaves

variable {arms : List Arm} {rem : List HoldE} {rest : List (Nat × VarId)} {ids : List UInt64}

private def ReplyArms (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg)
    (c : Cfg) (as : List Atom) (rq : Request) (rest : List (Nat × VarId)) (arms : List Arm) : Prop :=
  arms.length = rq.replies.size ∧
  ∀ ay ∈ arms.zip rq.replies.toList, ArmTo ke T W c.live ay.1 ay.2.tag ay.2.payload.toList
    (replyCfg cx { c with gam := forget c.gam (movedVars c.held (picks as.toArray rq.take)) } rest ay.2)

private theorem op_ask {ss : List Stmt} {ed : Edge} (hi : OpImpl cx ke T W c [] ss ed)
    (hc : c.ctl = .exec (.ask r) l as) :
    ss = [] ∧ ∃ rq rest arms, cx.sig.requests[r.toNat]? = some rq ∧ takeS c.held as rq.take.toList = some rest ∧
      ReplyArms cx ke T W c as rq rest arms ∧ ed = .ask (opRef rq.name r) as.toArray l arms.toArray := by
  cases hi with
  | ask he hr ht hl ha _ =>
    rw [hc] at he
    cases he
    exact ⟨rfl, _, _, _, hr, ht, ⟨hl, ha⟩, rfl⟩
  | _ => simp_all

private theorem answered (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = .run) (hc : c.ctl = .exec (.ask r) l as) (hb : ke.blocks[fr.block]? = some blk)
    (hed : blk.edge = .ask (opRef rq.name r) as.toArray l arms.toArray)
    (hr : cx.sig.requests[r.toNat]? = some rq) (ha : ReplyArms cx ke T W c as rq rest arms)
    (ht : takeAt st.held evs rq.take.toList = some rem) (sub : rem.Sublist st.held)
    (rel : LRel (HoldRel σ) rem rest) (hp : ids.Perm (rem.flatMap (·.val.tokens)))
    {idx : Nat} (hy : rq.replies[idx]? = some y) (hlen : vals.length = y.payload.size) :
    ∃ arm f, findArm arms.toArray y.tag = some arm ∧
      takeArm (kprog cx es) { fr with held := ids } arm vals
        (pickTokens vals ((kprog cx es).ownPos y.payload)) = .ok f ∧
      SimRelSoon cx ke T W eid es h (execE cx.p cx.e st (.reply idx vals store) (.ask r) evs, tr)
        (single store f, tr) := by
  obtain ⟨hn, hkind⟩ := reply_facts S.sigma hr hy
  let retired := movedVars c.held (picks as.toArray rq.take)
  let cb := replyCfg cx { c with gam := forget c.gam retired } rest
  obtain ⟨arm, hm, hfind, harm⟩ := find_reply
    (R := fun a y => ArmTo ke T W c.live a y.tag y.payload.toList (cb y))
    (arms := arms) hn (by simpa using ha.1)
    (fun ay hay => by
      have h := ha.2 ay hay
      exact ⟨by obtain ⟨_, _, tag, _⟩ := h; exact tag, h⟩)
    (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hy))
  obtain ⟨fparams, f, htake, hpc, hw, Af, he, hnd, hf, hty⟩ := reply_arm S A hc hb
    (by simp [hed, Edge.armBinds]; exact ⟨arm, hm, rfl⟩)
    (by simp [hed, Edge.targets]; exact ⟨arm, hm, rfl⟩)
    harm hlen ids (pickTokens vals (cx.sig.ownPos y.payload))
  rw [ownPos_entries]
  refine ⟨arm, _, hfind, htake, ?_⟩
  obtain ⟨At, live⟩ := after_take Af hc sub rel hp store
  have hr' : cx.p.sigma.requests[r.toNat]? = some rq := hr
  simp only [execE, hr', ht, hy]
  cases hk : y.kind with
  | normal =>
    obtain ⟨σ', Ag, hv, tags⟩ := acquire_agrees At rfl he hnd
      (fun z hz hm => hf z hz (live z hm)) hlen hty retired
    simp only [cb, replyCfg, hk] at hw
    exact checked_reply S Ag rfl hs hv tags hpc hw
  | fault | stop =>
    obtain ⟨hsz, hno⟩ := hkind (by simp [hk])
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp (hlen.trans hsz)
    simp only [cb, replyCfg, hk] at hw
    simp only [hno, pickTokens, Array.toList_empty, List.flatMap_nil, List.append_nil]
    exact Or.inl (exit_reply S At hs (by simp) he hpc hw)

private theorem ask_step (S : Setting cx ke T W eid es h) (M : Match cx ke T W eid σ st c fr vs)
    (hs : st.status = .run) (he : st.ctl = .exec (.ask r) evs) (hc : c.ctl = .exec (.ask r) l as)
    (hb : ke.blocks[fr.block]? = some blk)
    (hi : OpImpl cx ke T W c [] (blk.stmts.toList.drop fr.pc) blk.edge)
    (hpre : failedPre cx.p st (.ask r) evs = none) :
    SimOne cx ke T W eid es h (st, tr) (single st.store fr, tr) := by
  obtain ⟨hss, rq, rest, arms, hr, ht, ha, hed⟩ := op_ask hi hc
  have hv := M.ctl
  rw [he, hc] at hv
  have hag : LRel (VAgree (Match.ctx σ st c fr)) evs as := hv.2
  have hvals : evalAtoms fr.env as = some (evs.map EV.v) := evalAtoms_of_lrel hag
  obtain ⟨rem, htE, sub, rel, hp⟩ := take_results M.toAgrees hag (List.Sublist.refl _) M.held ht
  obtain ⟨ids, htK, perm⟩ := eraseAll_perm (l := pickTokens (evs.map EV.v) rq.take) (M.ledger.trans hp)
  have hrE : cx.p.sigma.requests[r.toNat]? = some rq := hr
  have hall : rq.pres.all (·.holds (kprog cx es) st.store (evs.map EV.v)) = true := by
    change rq.pres.all (·.holds cx.p.sigma st.store (evs.map EV.v)) = true
    simpa [failedPre, hrE] using hpre
  have hblk : fr.blk (kprog cx es) = blk := by
    simp [CoreK.Frame.blk, Program.entry, M.entry, S.entry, hb]
  have hpc : ¬fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp hss
  have hev : eventK (kprog cx es) (single st.store fr) = some (.ask r (evs.map EV.v)) := by
    simp [single, eventK, hblk, hpc, hed, hvals, opRef]
  have hw : waitsK (kprog cx es) (single st.store fr) = true := by
    simp [single, waitsK, hblk, hpc, hed]
  let pending := tr ++ [Event.ask r (evs.map EV.v)]
  apply sim_ask rfl
  suffices both : ∀ tr', SimRelSoon cx ke T W eid es h (execE cx.p cx.e st (h pending) (.ask r) evs, tr')
      (execEdge (kprog cx es) (single st.store fr) fr [] (h pending), tr') by
    have hstep (inp : Input) : step (kprog cx es) (single st.store fr) inp =
        execEdge (kprog cx es) (single st.store fr) fr [] inp := by simp [step, single, hblk, hpc]
    have hrun : (single st.store fr).status = .run := rfl
    simp [tE, tK, tstep, traced, hs, hrun, he, eventE, waitsE, hev, hw, hstep, stepE, hpre]
    exact both _
  intro tr'
  have host := S.host pending r (evs.map EV.v) (by simp [pending])
  generalize h pending = inp at host ⊢
  simp only [execEdge, hblk, hed, opRef, single, hvals, hr, hall, htK,
    Bool.not_true, Bool.false_eq_true, ite_false]
  cases inp with
  | none =>
    simp only [execE, hrE, htE]
    exact Or.inl ⟨rfl, hs, rfl, fun _ => ⟨c, fr, rfl, Or.inl ⟨σ, vs, M⟩⟩⟩
  | resume | stop =>
    simp only [execE, hrE, htE]
    exact Or.inl ⟨rfl, rfl, rfl, fun h => by cases h⟩
  | reply idx vals store =>
    obtain ⟨y, hy, hlen⟩ := host
    simp only [hr, Option.bind_some] at hy
    obtain ⟨arm, f, hf, htake, hrel⟩ :=
      answered (tr := tr') (store := store) S M.toAgrees hs hc hb hed hr ha htE sub rel perm hy hlen
    simp only [hy, hf, htake]
    exact hrel

/-! ## The precondition checks -/

private theorem prepend_quiet {x : State × List Event} {f : CoreK.Frame}
    (hstep : tK (kprog cx es) h (single store fr, tr) = (single store f, tr))
    (next : SimOne cx ke T W eid es h x (single store f, tr)) :
    SimOne cx ke T W eid es h x (single store fr, tr) := by
  right
  rcases next with ⟨hr, _⟩ | ⟨k, hr, ho⟩
  · refine ⟨0, by simpa only [iter, hstep] using hr, ?_⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact ⟨Or.inl rfl, fun _ => rfl⟩
  · refine ⟨k + 1, ?_, ?_⟩
    · rw [iter, hstep]
      exact hr
    · intro i hi
      cases i with
      | zero => exact ⟨Or.inl rfl, fun _ => rfl⟩
      | succ i =>
        rw [iter, hstep]
        exact ho i (Nat.le_of_succ_le_succ hi)

private theorem check_steps (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .exec (.ask r) l as) (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as)
    (htags : ∀ v ∈ evs, v.Below st.tags) (hb : ke.blocks[fr.block]? = some blk)
    {pr : Pre} {ok : VarId} {good bad : BlockId} {dest err : Block}
    (hss : blk.stmts.toList.drop fr.pc = [.check ok (cx.sig.findTy .bool) (pr.inst as.toArray)])
    (hedge : blk.edge = .case (.var ok) (checkArms good bad)) (hfresh : ok ∉ c.live)
    (hgood : ke.blocks[good.toNat]? = some dest) (hbad : ke.blocks[bad.toNat]? = some err) :
    ∃ f₁ f₂, tK (kprog cx es) h (single st.store fr, tr) = (single st.store f₁, tr) ∧
      tK (kprog cx es) h (single st.store f₁, tr) = (single st.store f₂, tr) ∧
      f₂.block = (if pr.holds cx.p.sigma st.store (evs.map EV.v) then good else bad).toNat ∧
      f₂.pc = 0 ∧ Agrees cx ke T W eid σ st c f₂ vs ∧ LRel (VAgree (Match.ctx σ st c f₂)) evs as := by
  have hblk : fr.blk (kprog cx es) = blk := by
    simp [CoreK.Frame.blk, Program.entry, A.entry, S.entry, hb]
  obtain ⟨hpc, hstmt, hend⟩ := stmt_at hss
  have hm : Stmt.check ok (cx.sig.findTy .bool) (pr.inst as.toArray) ∈ blk.stmts.toList :=
    hstmt ▸ Array.getElem_mem_toList hpc
  have hbound : ok.toNat < fr.env.size := by
    rw [A.envSize]; exact (S.lowered.binds _ _ hb).2.1 _ hm
  let b := pr.holds cx.p.sigma st.store (evs.map EV.v)
  let fr1 : CoreK.Frame := { fr with pc := fr.pc + 1, env := Env.bind fr.env [ok] [.bool b] }
  let fr2 : CoreK.Frame := { fr1 with block := (if b then good else bad).toNat, pc := 0 }
  have hev : evalAtoms fr.env as = some (evs.map EV.v) := evalAtoms_of_lrel hv
  have ht : (pr.inst as.toArray).test (kprog cx es) st.store fr.env = b :=
    Pre.test_inst (as := as.toArray) hev pr (kprog cx es) _
  have hf : ∀ z ∈ [ok], z ∉ c.live := by simpa using hfresh
  obtain ⟨Af, keep⟩ := bind_fresh A (by simp [hc]) hf (by
    intro b0 h0 z hz
    obtain rfl := List.mem_singleton.mp hz
    exact (S.lowered.inputs _ _ _ hb h0).2.2.1 _ hm) [.bool b]
  refine ⟨fr1, fr2, ?_, ?_, rfl, rfl, { Af with }, LRel.keep keep hv ?_ htags⟩
  · rw [tK_quiet (st := single st.store fr) rfl
      (by simp only [single, eventK, hblk, hpc, dite_true, hstmt]) (by simp [single, waitsK, hblk, hpc])]
    simp only [single, step, hblk, hpc, dite_true, hstmt]
    simp [execStmt, inst_vars hev, ht, fr1]
  · refine check_case (ks := single st.store fr1) (fr := fr1) (b := b)
      (dest := if b then dest else err) rfl rfl hblk hend hedge ?_ ?_
    · simp [fr1, Env.bind_one, Env.get_set_eq hbound]
    · simp [Program.entry, fr1, A.entry, S.entry]
      cases b
      · exact hbad
      · exact hgood
  · intro z hz
    rw [Cfg.live, List.mem_eraseDups, hc]
    exact List.mem_append_right _ hz

private theorem failed_check (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = .run) (he : st.ctl = .exec (.ask r) evs) (hc : c.ctl = .exec (.ask r) l as)
    {pr : Pre} {err : UInt32} (hp : failedPre cx.p st (.ask r) evs = some pr)
    (hr : cx.p.failOf pr.fault = some err) (hpc : fr.pc = 0)
    (hw : W fr.block = some { c with ctl := .exec (.ask err) l [.lit (.loc l)] }) :
    SimRel cx ke T W eid (tE cx.p cx.e h (st, tr)) (single st.store fr, tr) := by
  rw [tE_quiet hs (by simp [eventE, hs, he, hp]) (by simp [waitsE, hs, he, hp])]
  simp only [stepE, hs, he, hp, CoreE.raise, hr]
  refine ⟨rfl, rfl, rfl, fun _ =>
    ⟨{ c with ctl := .exec (.ask err) l [.lit (.loc l)] }, fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
  have hk := A.kont
  simp only [KontOk, hc] at hk
  exact { toAgrees := { A with kont := hk }
          code := Or.inl (at_target S.lowered hw hpc)
          ctl := ⟨rfl, .cons ⟨rfl, by simp [ValRel]⟩ .nil⟩
          wellScoped := by intro _ he; cases he
          todo := fun _ _ h => by cases h
          ctlTags := by simp [Ctl.evs, EV.Below] }

/-- The initial frame has its original code. Every successful check enters
the next block at pc zero, so when the checks run out its ask is at the end
of the statement list, as required by WaitAt. -/
private theorem check_chain (S : Setting cx ke T W eid es h)
    (hs : st.status = .run) (he : st.ctl = .exec (.ask r) evs) (hc : c.ctl = .exec (.ask r) l as)
    (htags : ∀ v ∈ evs, v.Below st.tags) (pres : List Pre)
    (hp : failedPre cx.p st (.ask r) evs = pres.find? (!·.holds cx.p.sigma st.store (evs.map EV.v)))
    (A : Agrees cx ke T W eid σ st c fr vs) (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as)
    (hb : ke.blocks[fr.block]? = some blk) (here : CodeAt cx ke T W st.store c fr ∨ fr.pc = 0)
    (hi : OpImpl cx ke T W c ((pres.map fun pr => (pr.inst as.toArray, pr.fault)).filter (!·.1.ground))
      (blk.stmts.toList.drop fr.pc) blk.edge) :
    SimOne cx ke T W eid es h (st, tr) (single st.store fr, tr) := by
  induction pres generalizing fr blk with
  | nil =>
    change failedPre cx.p st (.ask r) evs = none at hp
    change OpImpl cx ke T W c [] _ _ at hi
    have code : CodeAt cx ke T W st.store c fr := by
      rcases here with hcode | hpc
      · exact hcode
      obtain ⟨hss, rq, _, _, hr, _⟩ := op_ask hi hc
      have hrE : cx.p.sigma.requests[r.toNat]? = some rq := hr
      have hsz := congrArg List.length hss
      refine Or.inr ⟨blk, hb, by simpa [hpc, eq_comm] using hsz, Or.inl
        ⟨r, l, as, rq, evs.map EV.v, hc, hr, by rwa [hss] at hi, evalAtoms_of_lrel hv, ?_⟩⟩
      simpa [failedPre, hrE, LCx.sig] using hp
    exact ask_step S
      { toAgrees := A
        code := code
        ctl := by rw [he, hc]; exact ⟨rfl, hv⟩
        wellScoped := by simp [he]
        todo := by simp [he]
        ctlTags := by rw [he]; exact htags } hs he hc hb hi hp
  | cons pr pres ih =>
    rw [List.find?_cons] at hp
    simp only [List.map_cons, List.filter_cons] at hi
    cases hg : (pr.inst as.toArray).ground with
    | true =>
      have hval : evalAtoms fr.env as.toArray.toList = some (evs.map EV.v) := evalAtoms_of_lrel hv
      have ht : pr.holds cx.p.sigma st.store (evs.map EV.v) = true :=
        (Pre.test_inst hval pr _ _).symm.trans (Fact.ground_holds hg _ _ _)
      simp only [ht, Bool.not_true] at hp
      simp only [hg, Bool.not_true, Bool.false_eq_true, ite_false] at hi
      exact ih hp A hv hb here hi
    | false =>
      simp only [hg, Bool.not_false, ite_true] at hi
      generalize hss : blk.stmts.toList.drop fr.pc = ss, hed : blk.edge = ed at hi
      cases hi with
      | @check _ _ _ _ _ _ _ err ok good bad dest hc' hfail _ _ hfresh _ hgood _ hnext hbad hw =>
        rw [hc] at hc'
        cases hc'
        obtain ⟨b, herr, _⟩ := hbad
        obtain ⟨f₁, f₂, h1, h2, hblock, hpc, Af, hv'⟩ :=
          check_steps (tr := tr) S A hc hv htags hb hss hed hfresh hgood herr
        apply prepend_quiet h1
        cases ht : pr.holds cx.p.sigma st.store (evs.map EV.v) with
        | false =>
          simp only [ht, Bool.not_false] at hp
          simp only [ht, Bool.false_eq_true, ite_false] at hblock
          right
          refine ⟨0, ?_, ?_⟩
          · simp only [iter, h2]
            exact failed_check S Af hs he hc hp hfail hpc (by rw [hblock]; exact hw)
          · intro i hi
            obtain rfl := Nat.eq_zero_of_le_zero hi
            exact ⟨Or.inl rfl, fun _ => rfl⟩
        | true =>
          simp only [ht, Bool.not_true] at hp
          simp only [ht, ite_true] at hblock
          apply prepend_quiet h2
          exact ih hp Af hv' (hblock.symm ▸ hgood) (Or.inr hpc) (by rw [hpc]; exact hnext)

/-- A request. -/
theorem step_ask : CaseGoal fun _ st => ∃ r args, st.ctl = .exec (.ask r) args := by
  rintro cx ke T W eid es h ⟨st, tr⟩ ⟨ks, tr'⟩ S ⟨htr, hst, hsto, hm⟩ hs ⟨r, evs, he⟩
  simp only at htr hst hsto hm hs he
  subst tr'
  obtain ⟨c, fr, hstack, hm⟩ := hm hs
  have hks : ks = single st.store fr := by
    rw [hsto, single, ← hstack, ← hs, hst]
  rw [hks]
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
    rw [he] at ht
    exact check_chain S hs he hc ht ((cx.sig.requests[r.toNat]?).map Request.pres |>.getD [])
      rfl M.toAgrees hv hb (Or.inl M.code) (impl_exec hi hc)
  · rcases wait with ⟨_, _, _, rq, vals, hc', hr, hi, hev, hp⟩ | ⟨_, _, _, _, _, _, _, _, _, hc', _⟩
    · rw [hc] at hc'
      cases hc'
      have hvals : evalAtoms fr.env as = some (evs.map EV.v) := evalAtoms_of_lrel hv
      rw [hvals] at hev
      cases hev
      apply ask_step S M hs he hc hb
      · rw [List.drop_eq_nil_iff.mpr (by simp [hpc])]
        exact hi
      · simpa [failedPre, ← show cx.sig = cx.p.sigma from rfl, hr] using hp
    · rw [hc] at hc'
      cases hc'

end CoreE
