/-
Theorem 2, step 4: a callee's last step, which returns to its caller.
-/
module

public import CoreE.Proof.Reply
public import CoreE.Proof.Gen
public import CoreK.Proof.Soundness
import all CoreK.Syntax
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
  {fr : CoreK.Frame} {vs : List EVar} {tr : List Event}
  {evs : List EV} {as : List Atom}
  {blk : Block} {ps : List VarId} {vals : List Value} {y : Reply}
  {tail : List CoreK.Frame} {ks : CoreK.State} {k : ExitKind} {given handed : List Value}
  {ce : Contract} {arms : List Arm} {arm : Arm} {hs : List (Nat × VarId)}

/-! As for a request's reply, the arm binds the payload and the target block binds it
again. The suspended caller has already retired its moved inputs. -/

/-! ## Exits and the stop self-check -/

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

private inductive Payload (p : Program) (ce : Contract) : ExitKind → List Value → List Value → Prop
  | ok {vals : List Value} : vals.length = ce.outputs.size →
      Payload p ce .ok vals (pickTokens vals (p.ownPos ce.outputs))
  | fault (v : Value) : Payload p ce .fault [v] []
  | stop (v : Value) : Payload p ce .stop [v] []

/-- What the callee gives by its own contract `f` it gives by the one that the caller goes by. -/
private theorem Payload.by {p : Program} {f : Contract} (R : Returns ce f) (data : Payload p f k vals given) :
    Payload p ce k vals given := by
  cases data with
  | ok hl => rw [R.outputs] at hl ⊢; exact .ok hl
  | fault v => exact .fault v
  | stop v => exact .stop v

private theorem end_step (S : Setting cx ke T W eid es) (E : MatchExit cx ke T W eid st c fr)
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
  · exact .inl (.inl (.inl (.inl (names_forget (names_forget hz)))))
  · exact .inl (.inl (.inl (.inr (sub.subset hz))))
  · exact .inl (.inl (.inr hz))
  · exact .inl (.inr hz)

private def ArmFor (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg)
    (c : Cfg) (as : List Atom) (ce : Contract) (a : Arm) (k : ExitKind) : Prop :=
  ArmTo ke T W c.live a k.tag (exitReply cx ce ⟨k⟩).payload.toList
    (replyCfg cx (callArm cx c as ce k) c.held (exitReply cx ce ⟨k⟩))

private theorem call_arms {o : Op} {l : Loc} {ss : List Stmt} {ed : Edge}
    (hi : OpImpl cx ke T W c [] ss ed) (hc : c.ctl = .exec o l as) (call : o.calls = true)
    (hce : cx.p.callOf o = some ce) (ht : takeS c.held as (cx.sig.ownPos ce.inputs).toList = some hs) :
    ∃ arms : List Arm, ed = .call (calleeOf o ce) as.toArray l arms.toArray ∧
      arms.length = (callExits cx ce).length ∧
      ∀ ax ∈ arms.zip (callExits cx ce), ArmFor cx ke T W (callCfg cx c as ce hs) as ce ax.1 ax.2.kind := by
  cases o <;> cases call <;> cases hi with
  | call hc' hce' _ _ _ ht' hl ha _ =>
    rw [hc] at hc'; cases hc'
    rw [hce] at hce'; cases hce'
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

private theorem take_exit (S : Setting cx ke T W cl.entry es)
    (A : Agrees cx ke T W cl.entry σ { cl.st with store := done.store } c fr vs)
    (hc : c.ctl = .ret []) (hr : cl.st.status = .run) (he : cx.p.entry cl.entry = cx.e)
    (hce : cl.contract cx.p = ce)
    (armed : (ce.exits.any (·.kind == k) && (k != .stop || cx.c.ctxs.contains .run)) = true)
    (data : Payload cx.sig ce k vals given) (hb : ke.blocks[fr.block]? = some blk)
    (hz : arm.binds ∈ blk.edge.armBinds.toList) (ht : arm.target ∈ blk.edge.targets.toList)
    (ha : ArmFor cx ke T W c as ce arm k) :
    ∃ f, takeArm (kprog cx es) fr arm vals given = .ok f ∧
      After cx ke T W cl.entry es h tail tr (returnE cx.p cl rest done k vals []).top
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
  obtain ⟨ps, f, htake, hpc, hw, Af, hev, hn, hf, hty⟩ := reply_arm S A' (by simp [hc]) hb hz ht harm hlen fr.held given
  have Af : Agrees cx ke T W cl.entry σ _ _ { f with held := fr.held } vs := { Af with ledger := A'.ledger }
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
    exact Or.inl ⟨exit_all S Af hr rfl rfl (by simp) hev hpc hw, fun _ => rfl⟩

/-- The call edge in the suspended frame has its arms by the contract that the
caller goes by, which covers how the callee exits. Delivery uses the callee's store
even when the caller cannot continue. -/
private theorem delivery {w : Wit} (S : Setting w.cx w.ke w.T w.W cl.entry es)
    (M : CallerMatch w cl.entry callee cl.st fr) (he : w.cx.p.entry cl.entry = w.cx.e)
    (decl : (contract w.cx.p (w.cx.p.entry callee)).exits.any (·.kind == k) = true)
    (data : Payload w.cx.sig (contract w.cx.p (w.cx.p.entry callee)) k vals given)
    (hstore : done.store = ks.store) (hr : ks.status = .run) :
    After w.cx w.ke w.T w.W cl.entry es h tail tr (returnE w.cx.p cl rest done k vals handed).top
      (deliver (kprog w.cx es) ks (fr :: tail) k vals given handed) := by
  cases handed with
  | cons a handed =>
    exact Or.inl ⟨⟨rfl, rfl, hstore, fun e => by cases e⟩, fun e => by cases e⟩
  | nil =>
    obtain ⟨o, args, c, l, as, ce, hs, blk, σ, vs, hctl, call, hc, hcall, R, ht, hb, hi, A⟩ := M.call
    have hce : cl.contract w.cx.p = ce := by simp [Caller.contract, State.call?, M.run, hctl, call, hcall]
    replace decl : ce.exits.any (·.kind == k) = true := by
      simp only [Array.any_eq_true'] at decl ⊢
      obtain ⟨x, hx, e⟩ := decl
      obtain ⟨y, hy, same⟩ := R.exits x hx
      exact ⟨y, hy, by rw [same]; exact e⟩
    replace data := data.by R
    obtain ⟨arms, hed, hl, ha⟩ := call_arms hi hc call hcall ht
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

private theorem entry_setting (H : StackSetting p es wit) (hi : eid < p.entries.size) :
    (wit eid).cx.p = p ∧ p.entry eid = (wit eid).cx.e ∧ contract p (p.entry eid) = (wit eid).cx.c ∧
      Setting (wit eid).cx (wit eid).ke (wit eid).T (wit eid).W eid es := by
  obtain ⟨hp, he, hc, hk, hl⟩ := H.wit eid hi
  have ent : p.entry eid = p.entries[eid] := by simp [EProgram.entry, hi]
  refine ⟨hp, ent.trans he.symm, by rw [ent, contract, hc]; rfl, hl, hk, ?_, ?_⟩
  · rw [LCx.sig, hp, he]; exact hc
  · rw [LCx.sig, hp]; exact H.sigma

private theorem return_step (hr : st.status = .run) (hc : st.ctl = .clean [] (.exit k vals given handed)) :
    tP p h (⟨callee, st, cl :: rest⟩, tr) = (returnE p cl rest st k vals handed, tr) := by
  simp [tP, tstep, traced, eventE, waitsE, stepP, State.call?, stepE, hr, hc, cleanE]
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
      StackSetting p es wit → SimRelP p wit x y → x.1.top.status = .run → x.1.calls ≠ [] →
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
    have next := delivery (h := h) (rest := rest) (handed := handed) (tail := tail) (tr := tr) (done := st)
      S' M (by rw [hp', he']) (by rw [hp']; exact decl) (by rw [LCx.sig, hp']; exact data) hstore hr
    simp only [kprog, LCx.sig, hp'] at next
    exact lift_after (return_step hrun hc) hK hr hcl hp' older next

end CoreE
