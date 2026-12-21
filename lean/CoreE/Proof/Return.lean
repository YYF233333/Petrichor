/-
Theorem 2, step 4: a callee's last step, which returns to its caller.
-/
import CoreE.Proof.Reply
import CoreE.Proof.Gen
import CoreK.Proof.Soundness

namespace CoreE
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {tr : List Event}
  {evs : List EV} {as : List Atom}
  {blk : Block} {ps : List VarId} {vals : List Value} {y : Reply}
  {tail : List CoreK.Frame} {ks : CoreK.State} {k : ExitKind} {given handed : List UInt64}
  {ce : Contract} {arms : List Arm} {arm : Arm} {hs : List (Nat × VarId)}

/-! As for a request's reply, the arm binds the payload and the target block binds it
again. The suspended caller has already retired its moved inputs. -/

private theorem reply_arm (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret []) (hb : ke.blocks[fr.block]? = some blk)
    {cb : List VarId → Cfg}
    (hzB : arm.binds ∈ blk.edge.armBinds.toList) (ht : arm.target ∈ blk.edge.targets.toList)
    (ha : ArmTo ke T W c.live arm y.tag y.payload.toList cb) (hlen : vals.length = y.payload.size)
    (acquired : List UInt64) :
    ∃ ps f, takeArm (kprog cx es) fr arm vals acquired =
        .ok { f with held := f.held ++ acquired } ∧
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

/-- The caller at the top of the stack after delivery. The older frames
matter only if execution continues. -/
private def Together (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat)
    (tail : List CoreK.Frame) (tr : List Event) (st : State) (s : CoreK.State) : Prop :=
  SimRel cx ke T W eid (st, tr) ({ s with stack := s.stack.take 1 }, tr) ∧
    (st.status = .run → s.stack.drop 1 = tail)

/-- A caller in sync(i) may need one silent context test after delivery. -/
private def After (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg) (eid : Nat)
    (es : Array Entry) (h : THost) (tail : List CoreK.Frame) (tr : List Event) (st : State) (s : CoreK.State) : Prop :=
  Together cx ke T W eid tail tr st s ∨
    (s.status = .run ∧ ∃ s', tK (kprog cx es) h (s, tr) = (s', tr) ∧ Together cx ke T W eid tail tr st s')

/-- For sync(i) the generated case reaches the return block silently. -/
private theorem sync_return_after (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret as) (hs : st.status = .run)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as) (ht : ∀ v ∈ evs, v.Below st.tags)
    {cv : VarId} {s : UInt32} {n : Nat}
    (hw : W fr.block = some { c with ctl := .plan cv s (.ret as) })
    (hcv : evalAtom fr.env (.var cv) = some (.ctx .sync n)) :
    After cx ke T W eid es h tail tr { st with ctl := .ret evs } ⟨fr :: tail, st.store, .run⟩ := by
  obtain ⟨b, hb, himpl⟩ := S.lowered.blocks _ _ hw
  obtain ⟨hss, i, go, t, chk, hed, hi, ⟨bg, hg, hps⟩, hgo⟩ := impl_plan_ret himpl rfl
  have hi' : ∀ z ∈ [i], z ∉ c.live := by simpa [Cfg.live, hc, SCtl.vars, SPlanNext.vars] using hi
  have hib : #[i] ∈ b.edge.armBinds.toList := by simp [hed, Edge.armBinds]
  obtain ⟨Ai, keep⟩ := bind_fresh A (by simp [hc]) hi'
    (fun b0 h0 => (S.lowered.inputs _ _ _ hb h0).2.2.2 _ hib) [.int (Int64.ofNat n)]
  let f : CoreK.Frame :=
    { fr with block := go.toNat, pc := 0, env := Env.bind fr.env [i] [.int (Int64.ofNat n)] }
  have Af : Agrees cx ke T W eid σ st c f vs := { Ai with }
  have hv' : LRel (VAgree (Match.ctx σ st c f)) evs as := LRel.keep keep hv
    (fun z hz => by rw [Cfg.live, List.mem_eraseDups, hc]; exact List.mem_append_right _ hz) ht
  have hw' : W f.block = some c := by rw [← hc] at hgo; exact hgo
  have hblk : fr.blk (kprog cx es) = b := by simp [CoreK.Frame.blk, Program.entry, A.entry, S.entry, hb]
  have hsz : b.stmts.size = 0 := by simpa using congrArg List.length hss
  refine Or.inr ⟨rfl, ⟨f :: tail, st.store, .run⟩, ?_, returned S.lowered Af hc hs hv' ht rfl hw', fun _ => rfl⟩
  rw [tK_quiet rfl (by simp [eventK, hblk, hsz, hed]) (by simp [waitsK, hblk, hsz, hed])]
  simp [step, hblk, hsz, execEdge, hed, hcv, caseTag, findArm, takeArm, goto, Program.entry,
    A.entry, S.entry, hg, hps, evalAtoms, Env.bind, f]

private theorem checked_reply (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret as) (hs : st.status = .run)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as) (ht : ∀ v ∈ evs, v.Below st.tags) (hpc : fr.pc = 0)
    (hw : W fr.block = some (checkedCfg cx c (.ret as) c)) :
    After cx ke T W eid es h tail tr (checked cx.p cx.e st (.ret evs)) ⟨fr :: tail, st.store, .run⟩ := by
  unfold checkedCfg at hw
  unfold checked
  rcases plan_cases A with ⟨hk, he⟩ | ⟨cv, s, n, hk, ⟨he, hcv⟩ | ⟨he, hcv⟩⟩
  · simp only [hk] at hw
    simp only [he, goOn]
    exact Or.inl ⟨returned S.lowered A hc hs hv ht hpc hw, fun _ => rfl⟩
  · simp only [hk] at hw
    simp only [he, goOn]
    exact sync_return_after S A hc hs hv ht hw hcv
  · simp only [hk] at hw
    simp only [he]
    have kont := A.kont
    simp only [KontOk, hc] at kont
    refine Or.inl ⟨⟨rfl, hs, rfl, fun _ =>
      ⟨{ c with ctl := .plan cv s (.ret as) }, fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩, fun _ => rfl⟩
    exact { toAgrees := { A with kont := kont }
            code := Or.inl (at_target S.lowered hw hpc)
            ctl := ⟨rfl, hcv, hv⟩
            wellScoped := by intro _ e; cases e
            todo := fun _ _ h => by cases h
            ctlTags := ht }

/-! ## The callee's end edge -/

-- Computing ownership follows base classes. Changing the entries leaves

private theorem exit_match (M : Match cx ke T W eid σ st c fr vs)
    (he : st.ctl = .clean [] (.exit k vals given handed)) (hp : fr.held.Perm (given ++ handed)) :
    MatchExit cx ke T W eid st c fr := by
  have hr := M.ctl
  rw [he] at hr
  cases hc : c.ctl <;> rw [hc] at hr <;> simp only [CtlRel] at hr
  case clean todo next =>
    obtain ⟨rfl, hn⟩ := hr
    cases next with
    | exit k' as hand =>
      obtain ⟨rfl, hv, hg, hh⟩ := hn
      exact ⟨M.entry, codeAt_first M.code (by simp [hc]), k, vals, given, handed,
        as, hand, he, hc, hv, hg, hh, hp⟩
    | _ => cases hn
  all_goals contradiction

private theorem impl_end {ss : List Stmt} {ed : Edge} {hand : List VarId}
    (hi : Impl cx ke T W c ss ed) (hc : c.ctl = .clean [] (.exit k as hand)) :
    ss = [] ∧ (exitOf cx k).isSome ∧ (k ≠ .ok → as.length = 1) ∧ (k = .ok → as.length = cx.c.outputs.size) ∧
      ed = match k with
        | .ok => .endOk as.toArray hand.toArray
        | .fault => .endFault (as.headD (.lit .none)) hand.toArray
        | .stop => .endStop (as.headD (.lit .none)) hand.toArray := by
  cases hi with
  | silent hs => cases hs <;> simp_all
  | endOk he hx hn =>
    rw [hc] at he; cases he
    exact ⟨rfl, hx, by simp, fun _ => hn, rfl⟩
  | endFault he hl hx | endStop he hl hx =>
    rw [hc] at he; cases he
    exact ⟨rfl, hx, fun _ => hl, by simp, rfl⟩
  | _ => simp_all

private inductive Payload (p : Program) (ce : Contract) : ExitKind → List Value → List UInt64 → Prop
  | ok {vals : List Value} : vals.length = ce.outputs.size →
      Payload p ce .ok vals (pickTokens vals (p.ownPos ce.outputs))
  | fault (v : Value) : Payload p ce .fault [v] []
  | stop (v : Value) : Payload p ce .stop [v] []

private theorem end_step (S : Setting cx ke T W eid es h) (E : MatchExit cx ke T W eid st c fr)
    (he : st.ctl = .clean [] (.exit k vals given handed))
    (hr : ks.status = .run) (hs : ks.stack = fr :: tail) :
    cx.c.exits.any (·.kind == k) = true ∧ Payload cx.sig cx.c k vals given ∧
    tK (kprog cx es) h (ks, tr) = (deliver (kprog cx es) ks tail k vals given handed, tr) := by
  obtain ⟨_, _, _, _, as, hand, hn, hc, hv, hg, hh, hp⟩ := E.next
  rw [he] at hn; cases hn
  obtain ⟨blk, hb, hi⟩ := E.code
  obtain ⟨hss, hx, hl, hn, hed⟩ := impl_end hi hc
  obtain ⟨e, hex⟩ := Option.isSome_iff_exists.mp hx
  have found : cx.c.exits.find? (·.kind == k) = some e := hex
  constructor
  · obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_of_find?_eq_some found)
    have test := Array.find?_some found
    exact Array.any_eq_true.mpr ⟨i, hi, test⟩
  have hblk : fr.blk (kprog cx es) = blk := by
    simp [CoreK.Frame.blk, Program.entry, E.entry, S.entry, hb]
  have hpc : ¬ fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp hss
  have hhand : handOf fr hand.toArray = some handed := by simpa [handOf] using hh
  have erase := eraseAll_self hp
  rw [tK_quiet hr (by cases k <;> simp [eventK, hr, hs, hblk, hpc, hed])
    (by cases k <;> simp [waitsK, hr, hs, hblk, hpc, hed])]
  cases k with
  | ok =>
    have hcon : (kprog cx es).contractOf ((kprog cx es).entry fr.entry).name = some cx.c := by
      simp only [Program.entry, kprog, E.entry, S.entry, Option.getD_some, S.lowered.name]
      exact S.contract
    simp only [ite_true, hex, Option.map_some, Option.getD_some] at hg
    subst given
    refine ⟨.ok ((evalAtoms_spec hv).1.trans (hn rfl)), ?_⟩
    simp [step, hr, hs, hblk, hpc, execEdge, hed, hcon, found, hv, hhand,
      show (kprog cx es).ownPos = cx.sig.ownPos from ownPos_entries cx.sig es, erase]
  | fault | stop =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (hl (by simp))
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp (evalAtoms_spec hv).1
    have ha := (evalAtoms_spec hv).2 0 (by simp) (by simp)
    change evalAtom fr.env a = some v at ha
    simp at hg
    subst given
    simp only [List.nil_append] at erase
    constructor
    · constructor
    · simp [step, hr, hs, hblk, hpc, execEdge, hed, finish, ha, hhand, erase]

/-! ## The suspended caller's arm -/

private theorem live_call (ht : takeS c.held as (cx.sig.ownPos ce.inputs).toList = some hs) :
    ∀ z ∈ (callCfg cx c as ce hs).live, z ∈ c.live := by
  have sub := (takeS_sublist ht).map Prod.snd
  simp only [callCfg, Cfg.live, List.mem_eraseDups, List.mem_append, SCtl.vars,
    atomVars, List.filterMap_nil, List.not_mem_nil, or_false]
  rintro z (((hz | hz) | hz) | hz)
  · refine .inl (.inl (.inl (.inl ?_)))
    have hm : Atom.var z ∈ (callCfg cx c as ce hs).gam.toList.filterMap id := mem_atomVars.mp hz
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hm
    change a = _ at he
    subst a
    simp only [callCfg, forget, Array.toList_map, List.mem_map] at ha
    obtain ⟨a, ha, h⟩ := ha
    apply mem_atomVars.mpr
    refine List.mem_filterMap.mpr ⟨a, ha, ?_⟩
    cases a with
    | none => cases h
    | some a => cases a with
      | lit => cases h
      | var => split at h <;> simp_all
  · exact .inl (.inl (.inl (.inr (sub.subset hz))))
  · exact .inl (.inl (.inr hz))
  · exact .inl (.inr hz)

private def ArmFor (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg)
    (c : Cfg) (as : List Atom) (ce : Contract) (a : Arm) (k : ExitKind) : Prop :=
  ArmTo ke T W c.live a k.tag (exitReply cx ce ⟨k⟩).payload.toList
    (replyCfg cx (callArm cx c as ce k) c.held (exitReply cx ce ⟨k⟩))

private theorem call_arms {f : UInt32} {l : String} {fe : EEntry} {ss : List Stmt} {ed : Edge}
    (hi : OpImpl cx ke T W c [] ss ed) (hc : c.ctl = .exec (.direct f) l as)
    (he : cx.p.entries[f.toNat]? = some fe) (hcon : cx.sig.contractOf fe.name = some ce)
    (ht : takeS c.held as (cx.sig.ownPos ce.inputs).toList = some hs) :
    ∃ arms : List Arm, ed = .call (.op (opRef fe.name f)) as.toArray l arms.toArray ∧
      arms.length = (callExits cx ce).length ∧
      ∀ ax ∈ arms.zip (callExits cx ce), ArmFor cx ke T W (callCfg cx c as ce hs) as ce ax.1 ax.2.kind := by
  cases hi with
  | direct hc' he' hcon' _ _ _ ht' hl ha _ =>
    rw [hc] at hc'; cases hc'
    rw [he] at he'; cases he'
    rw [hcon] at hcon'; cases hcon'
    rw [ht] at ht'; cases ht'
    refine ⟨_, rfl, hl, ?_⟩
    rintro ⟨a, ⟨k⟩⟩ hm
    obtain ⟨zs, ps, tag, binds, args, nz, np, ty, fz, fp, dz, dp, par, hw⟩ := ha _ hm
    have sub := live_call ht
    refine ⟨zs, ps, tag, binds, args, nz, np, ty, fun z hz h => fz _ hz (sub z h),
      fun p hp h => fp _ hp (sub p h), dz, dp, par, ?_⟩
    cases k <;> exact hw
  | _ => simp_all

private theorem return_arm (decl : ce.exits.any (·.kind == k) = true)
    (hl : arms.length = (callExits cx ce).length)
    (ha : ∀ ax ∈ arms.zip (callExits cx ce), ArmFor cx ke T W c as ce ax.1 ax.2.kind) :
    (findArm arms.toArray k.tag = none ∧ (k != .stop || cx.c.ctxs.contains .run) = false) ∨
    ∃ a ∈ arms, findArm arms.toArray k.tag = some a ∧ (k != .stop || cx.c.ctxs.contains .run) = true ∧
      ArmFor cx ke T W c as ce a k := by
  rw [← Array.any_toList, List.any_eq_true] at decl
  obtain ⟨⟨kind⟩, hm, he⟩ := decl
  change (kind == k) = true at he
  obtain rfl := beq_iff_eq.mp he
  cases hf : findArm arms.toArray kind.tag with
  | none =>
    refine Or.inl ⟨rfl, Bool.eq_false_iff.mpr fun allowed => ?_⟩
    have hx : (⟨kind⟩ : ExitSpec) ∈ (arms.zip (callExits cx ce)).map Prod.snd := by
      rw [List.map_snd_zip (Nat.le_of_eq hl.symm)]
      exact List.mem_filter.mpr ⟨hm, allowed⟩
    obtain ⟨⟨a, x⟩, haz, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, tag, _⟩ := ha _ haz
    exact Array.find?_eq_none.mp hf a (by simpa using (List.of_mem_zip haz).1) (beq_iff_eq.mpr tag)
  | some a =>
    obtain ⟨ham, htag⟩ := findArm_mem hf
    have ha' : a ∈ arms := by simpa using ham
    have hm' : a ∈ (arms.zip (callExits cx ce)).map Prod.fst := by
      rw [List.map_fst_zip (Nat.le_of_eq hl)]
      exact ha'
    obtain ⟨⟨b, ⟨j⟩⟩, hbx, rfl⟩ := List.mem_map.mp hm'
    obtain ⟨_, _, tag, _⟩ := ha _ hbx
    have eq : j = kind := by
      have eq : j.tag = kind.tag := tag.symm.trans htag
      cases j <;> cases kind <;> first | rfl | exact absurd eq (by decide)
    subst j
    exact Or.inr ⟨b, ha', rfl, (List.mem_filter.mp (List.of_mem_zip hbx).2).2, ha _ hbx⟩

variable {cl : Caller} {rest : List Caller} {callee : Nat} {done : State}

private theorem take_exit (S : Setting cx ke T W cl.entry es h)
    (A : Agrees cx ke T W cl.entry σ { cl.st with store := done.store } c fr vs)
    (hc : c.ctl = .ret []) (hr : cl.st.status = .run) (he : cx.p.entry cl.entry = cx.e)
    (hce : contract cx.p (cx.p.entry callee) = ce)
    (armed : (ce.exits.any (·.kind == k) && (k != .stop || cx.c.ctxs.contains .run)) = true)
    (data : Payload cx.sig ce k vals given) (hb : ke.blocks[fr.block]? = some blk)
    (hz : arm.binds ∈ blk.edge.armBinds.toList) (ht : arm.target ∈ blk.edge.targets.toList)
    (ha : ArmFor cx ke T W c as ce arm k) :
    ∃ f, takeArm (kprog cx es) fr arm vals given = .ok f ∧
      After cx ke T W cl.entry es h tail tr (returnE cx.p callee cl rest done k vals []).top
        ⟨f :: tail, done.store, .run⟩ := by
  let r := exitReply cx ce ⟨k⟩
  have htag : r.tag = k.tag := by cases k <;> rfl
  have hlen : vals.length = r.payload.size := by
    cases data with
    | ok hl => exact hl
    | fault | stop => rfl
  obtain ⟨r0, hr0⟩ := callArm_eq cx c as ce k
  simp only [ArmFor, hr0] at ha
  have harm : ArmTo ke T W ({ c with runCtx := r0 } : Cfg).live arm r.tag r.payload.toList
      (replyCfg cx { c with runCtx := r0 } ({ c with runCtx := r0 } : Cfg).held r) := by
    rw [htag]; exact ha
  have A' : Agrees cx ke T W cl.entry σ { cl.st with store := done.store } { c with runCtx := r0 } fr vs :=
    { A with }
  obtain ⟨ps, f, htake, hpc, hw, Af, hev, hn, hf, hty⟩ := reply_arm S A' hc hb hz ht harm hlen given
  refine ⟨_, htake, ?_⟩
  simp only [returnE, he, contract_eq S, hce, armed, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false]
  cases data with
  | ok hl =>
    obtain ⟨σ', Ag, hv, tags⟩ := acquire_agrees (y := r) Af hc hev hn hf hlen hty []
    rw [forget_nil] at Ag hv
    exact checked_reply S Ag rfl hr hv tags hpc hw
  | fault v | stop v =>
    have same : ({ { c with runCtx := r0 } with ctl := .ret [], held := c.held } : Cfg) = { c with runCtx := r0 } := by
      rw [← hc]
    simp only [r, exitReply, replyCfg, same] at hw
    simp only [List.append_nil]
    exact Or.inl ⟨exit_reply S Af hr (by simp) hev hpc hw, fun _ => rfl⟩

/-- The call edge in the suspended frame is a call of this callee.
Delivery uses the callee's store even when the caller cannot continue. -/
private theorem delivery {w : Wit} (S : Setting w.cx w.ke w.T w.W cl.entry es h)
    (M : CallerMatch w cl.entry callee cl.st fr) (he : w.cx.p.entry cl.entry = w.cx.e)
    (decl : (contract w.cx.p (w.cx.p.entry callee)).exits.any (·.kind == k) = true)
    (data : Payload w.cx.sig (contract w.cx.p (w.cx.p.entry callee)) k vals given)
    (hstore : done.store = ks.store) (hr : ks.status = .run) :
    After w.cx w.ke w.T w.W cl.entry es h tail tr (returnE w.cx.p callee cl rest done k vals handed).top
      (deliver (kprog w.cx es) ks (fr :: tail) k vals given handed) := by
  cases handed with
  | cons a handed =>
    exact Or.inl ⟨⟨rfl, rfl, hstore, fun e => by cases e⟩, fun e => by cases e⟩
  | nil =>
    obtain ⟨f, args, c, l, as, fe, ce, hs, blk, σ, vs, hctl, hc, hfe, hcon, ht, hb, hi, A⟩ := M.call
    have hce : contract w.cx.p (w.cx.p.entry callee) = ce := by
      rw [← M.target f args hctl]
      have hcon' : w.cx.p.sigma.contractOf fe.name = some ce := hcon
      simp only [EProgram.entry, hfe, Option.getD_some, contract, hcon']
    rw [hce] at decl data
    obtain ⟨arms, hed, hl, ha⟩ := call_arms hi hc hfe hcon ht
    have hblk : fr.blk (kprog w.cx es) = blk := by
      simp [CoreK.Frame.blk, Program.entry, A.entry, S.entry, hb]
    simp only [deliver, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false, hblk, hed]
    rcases return_arm decl hl ha with ⟨hf, hno⟩ | ⟨a, hm, hf, hy, harm⟩
    · simp only [hf, returnE, he, contract_eq S, hce, hno, Bool.and_false, List.isEmpty_nil,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
      exact Or.inl ⟨⟨rfl, rfl, hstore, fun e => by cases e⟩, fun e => by cases e⟩
    · have A' : Agrees w.cx w.ke w.T w.W cl.entry σ { cl.st with store := done.store }
          (callCfg w.cx c as ce hs) fr vs := { A with }
      obtain ⟨g, htake, ok⟩ := take_exit (tail := tail) (tr := tr) (rest := rest)
        S A' rfl M.run he hce (by rw [decl, hy]; rfl) data hb
        (by simp [hed, Edge.armBinds]; exact ⟨a, hm, rfl⟩)
        (by simp [hed, Edge.targets]; exact ⟨a, hm, rfl⟩) harm
      simp only [hf, htake, hr, ← hstore]
      exact ok

/-! ## Returning with older callers still on the stack -/

variable {p : EProgram} {wit : Nat → Wit}

private theorem entry_setting (H : StackSetting p es wit h) (hi : eid < p.entries.size) :
    (wit eid).cx.p = p ∧ p.entry eid = (wit eid).cx.e ∧ contract p (p.entry eid) = (wit eid).cx.c ∧
      Setting (wit eid).cx (wit eid).ke (wit eid).T (wit eid).W eid es h := by
  obtain ⟨hp, he, hc, hk, hl⟩ := H.wit eid hi
  have ent : p.entry eid = p.entries[eid] := by simp [EProgram.entry, hi]
  refine ⟨hp, ent.trans he.symm, by rw [ent, contract, hc]; rfl, hl, hk, ?_, ?_, ?_⟩
  · rw [LCx.sig, hp, he]; exact hc
  · rw [LCx.sig, hp]; exact H.sigma
  · rw [LCx.sig, hp]; exact H.host

private theorem return_step (hr : st.status = .run) (hc : st.ctl = .clean [] (.exit k vals given handed)) :
    tP p h (⟨callee, st, cl :: rest⟩, tr) = (returnE p callee cl rest st k vals handed, tr) := by
  simp [tP, tstep, traced, eventE, waitsE, stepP, stepE, hr, hc, cleanE]
  rfl

private theorem lift_after {x : Run × List Event} {s : CoreK.State} {u : Run}
    (hP : tP p h x = (u, tr)) (hK : tK { p.sigma with entries := es } h (s, tr) = (ks, tr))
    (hr : s.status = .run) (hi : u.entry < p.entries.size) (hp : (wit u.entry).cx.p = p)
    (prev : LRel (fun (a : Caller × Nat) f => a.1.entry < p.entries.size ∧
        CallerMatch (wit a.1.entry) a.1.entry a.2 a.1.st f)
      (u.calls.zip (u.entry :: u.calls.map (·.entry))) tail)
    (next : After (wit u.entry).cx (wit u.entry).ke (wit u.entry).T (wit u.entry).W u.entry es h tail tr u.top ks) :
    SimOneP p es wit h x (s, tr) := by
  have lift {z : CoreK.State} (hz : Together (wit u.entry).cx (wit u.entry).ke (wit u.entry).T
      (wit u.entry).W u.entry tail tr u.top z) : SimRelP p wit (u, tr) (z, tr) := by
    refine ⟨hi, hz.1, fun hrun => ?_⟩
    simp only [hz.2 hrun]
    exact prev
  right
  rw [hP]
  rcases next with now | ⟨run, z, step, later⟩
  · refine ⟨0, ?_, ?_⟩
    · rw [iter, hK]; exact lift now
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact .inl rfl
  · simp only [kprog, LCx.sig, hp] at step
    refine ⟨1, ?_, ?_⟩
    · rw [iter, hK, iter, step]; exact lift later
    · intro i hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact .inl rfl
      · left
        rw [iter, hK]
        exact Prod.ext (run.trans hr.symm) rfl

/-- A callee's last step, which returns to its caller. -/
theorem step_return :
    ∀ (p : EProgram) (es : Array Entry) (wit : Nat → Wit) (h : THost) (x : Run × List Event)
      (y : CoreK.State × List Event),
      StackSetting p es wit h → SimRelP p wit x y → x.1.top.status = .run → x.1.calls ≠ [] →
      (∃ k vals given handed, x.1.top.ctl = .clean [] (.exit k vals given handed)) → SimOneP p es wit h x y := by
  intro p es wit h x y H R hrun calls exit
  rcases x with ⟨⟨i, st, cs⟩, tr⟩
  rcases y with ⟨s, tr'⟩
  obtain ⟨hi, ⟨ht, hstatus, hstore, top⟩, prev⟩ := R
  obtain ⟨k, vals, given, handed, hc⟩ := exit
  simp only at hi ht hstatus hstore top prev hrun calls hc
  subst tr'
  obtain ⟨cl, rest, rfl⟩ := List.exists_cons_of_ne_nil calls
  obtain ⟨c, fr, htop, hm⟩ := top hrun
  have E : MatchExit (wit i).cx (wit i).ke (wit i).T (wit i).W i st c fr := by
    rcases hm with ⟨_, _, M⟩ | E
    · have none : st.held.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
      exact exit_match M hc (by simpa [none] using (M.todo _ _ hc).2.2 _ _ _ _ rfl)
    · exact E
  have suspended := prev hrun
  simp only [List.map_cons, List.zip_cons_cons] at suspended
  generalize hd : s.stack.drop 1 = fs at suspended
  cases suspended with
  | @cons _ cf _ tail first older =>
    obtain ⟨hcl, M⟩ := first
    have stack : s.stack = fr :: cf :: tail := by
      have e := List.take_append_drop 1 s.stack
      rw [htop, hd] at e
      exact e.symm
    have hr := hstatus.symm.trans hrun
    obtain ⟨hp, _, hcon, S⟩ := entry_setting H hi
    obtain ⟨decl, data, hK⟩ := end_step (tr := tr) S E hc hr stack
    simp only [kprog, LCx.sig, hp, ← hcon] at decl data hK
    obtain ⟨hp', he', _, S'⟩ := entry_setting H hcl
    have next := delivery (rest := rest) (handed := handed) (tail := tail) (tr := tr) (done := st)
      S' M (by rw [hp', he']) (by rw [hp']; exact decl) (by rw [LCx.sig, hp']; exact data) hstore hr
    simp only [kprog, LCx.sig, hp'] at next
    exact lift_after (return_step hrun hc) hK hr hcl hp' older next

end CoreE
