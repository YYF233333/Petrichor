/-
Theorem 2, step 3: every running Core-E state that is not at a call steps as
the simulation asks (`step_single`), from the cases. A pop first runs the jump
to a merge block that the static continuation may start with.
-/
module

public import CoreE.Proof.StepSilent
public import CoreE.Proof.StepHoldPop
public import CoreE.Proof.StepCasePop
public import CoreE.Proof.StepMerge
public import CoreE.Proof.StepCheck
public import CoreE.Proof.StepPlan
public import CoreE.Proof.StepPark
public import CoreE.Proof.StepRelease
public import CoreE.Proof.StepCleanDone
public import CoreE.Proof.StepAsk
public import CoreE.Proof.StepSlot
import all CoreK.Semantics
import all CoreE.Syntax
import all CoreE.Semantics
import all CoreE.Lower
import all CoreE.Trace

public section

namespace CoreE
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {s : State} {tr : List Event} {st : CoreK.State}
  {σ : Nat → VarId} {c : Cfg} {fr : CoreK.Frame} {vs : List EVar} {b : BlockId}

/- `step_merge` gives a new Match but does not identify its static continuation.
   We can still induct on the chain of jumps in the code. A merge target
   must start at a return in W. A join definition starts at an evaluation,
   so even a loop through a join definition ends the chain. -/

private inductive FiniteMerges (ke : Entry) (W : Nat → Option Cfg) : BlockId → Prop where
  | step {b : BlockId} :
      (∀ {co as blk t}, W b.toNat = some co → co.ctl = .ret as → ke.blocks[b.toNat]? = some blk →
        blk.stmts.toList = [] → blk.edge = .jump t → FiniteMerges ke W t.block) →
      FiniteMerges ke W b

private def FiniteTargets (ke : Entry) (W : Nat → Option Cfg) (sk : List SFrame) (js : List JInfo) : Prop :=
  (∀ b l, SFrame.out b l ∈ sk → FiniteMerges ke W b) ∧ (∀ j ∈ js, FiniteMerges ke W j.block)

private theorem join_targets {defs : List (Label × List JParam × Expr)} {live : List VarId}
    {atK : List (EVar × VarId)} {plans : List Plan} (hj : JoinOk cx ke T W c defs b live atK plans)
    (old : ∀ j ∈ c.joins, FiniteMerges ke W j.block) :
    ∀ j ∈ c.joins ++ plans.map (·.info), FiniteMerges ke W j.block := by
  intro j hm
  rcases List.mem_append.mp hm with h | h
  · exact old j h
  obtain ⟨pl, hp, rfl⟩ := List.mem_map.mp h
  rw [← List.map_snd_zip (Nat.le_of_eq hj.len)] at hp
  obtain ⟨⟨d, p⟩, hd, rfl⟩ := List.mem_map.mp hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hw⟩ := hj.plan _ hd
  apply FiniteMerges.step
  intro co as _ _ he hc
  rw [hw] at he
  cases he
  cases hc

private theorem merge_target {base : Cfg} (hl : Lowered cx ke T W)
    (hb : ∀ co, W b.toNat = some co → SameBase co base)
    (ih : ∀ {co as t}, co.ctl = SCtl.ret as → SameBase co base →
      Impl cx ke T W co [] (.jump t) → FiniteMerges ke W t.block) :
    FiniteMerges ke W b := by
  apply FiniteMerges.step
  intro co as blk t hw hc hblk hs he
  obtain ⟨_, heq, hi⟩ := hl.blocks _ _ hw
  rw [hblk] at heq
  cases heq
  rw [hs, he] at hi
  exact ih hc (hb _ hw) hi

private theorem silent_decreases {d : Cfg} (hs : SStep cx ke T W c d) :
    d.msr + d.ctl.flag < c.msr + c.ctl.flag := by
  cases hs <;> simp only [Cfg.msr, scopeCfg, replaceCfg, jumpCfg, checkedCfg, exitBy, *]
  all_goals
    repeat' split
    all_goals simp only [exitCfg, SCtl.sz, SCtl.flag, SNext.w, SPlanNext.w, skSz, SFrame.sz, Expr.sz,
      Expr.szs] <;> omega

private theorem targets_step {d : Cfg} (hs : SStep cx ke T W c d) (hp : FiniteTargets ke W c.sk c.joins)
    (new : ∀ {b : BlockId} {base : Cfg}, (∀ co, W b.toNat = some co → SameBase co base) →
      2 < c.ctl.sz + c.ctl.flag → base.sk = c.sk → base.joins = c.joins → FiniteMerges ke W b) :
    FiniteTargets ke W d.sk d.joins := by
  cases hs with
  | case hc _ hb =>
    have hf := new hb (by simp [hc, SCtl.sz, SCtl.flag, Expr.sz]) rfl rfl
    exact ⟨by simpa using hf, hp.2⟩
  | join hc hj =>
    have hf := new hj.out (by simp [hc, SCtl.sz, SCtl.flag, Expr.sz]) rfl rfl
    exact ⟨by simpa using hf, join_targets hj hp.2⟩
  | _ =>
    try simp only [checkedCfg, exitBy]
    repeat' split
    all_goals
      simp [FiniteTargets, scopeCfg, replaceCfg, jumpCfg, exitCfg, *] at hp ⊢ <;>
        first | exact hp | exact hp.2

/-- A bare jump goes to a pending target or to one introduced by a silent
    step. For a fresh merge, the target resumes the same continuation at
    a return, whose control size plus flag is 2. Both recursive calls decrease. -/
private theorem finite_jump {t : Target} (hl : Lowered cx ke T W)
    (hi : Impl cx ke T W c [] (.jump t)) (hp : FiniteTargets ke W c.sk c.joins) :
    FiniteMerges ke W t.block := by
  induction hn : c.msr + c.ctl.flag using Nat.strongRecOn generalizing c t with
  | ind n ih =>
    cases hi with
    | silent hs hi =>
      refine ih _ (hn ▸ silent_decreases hs) hi (targets_step hs hp ?_) rfl
      intro b base hb hsz hk hj
      apply merge_target hl hb
      intro co as t hc hbase hi
      obtain ⟨_, hj', _, hk'⟩ := hbase
      refine ih (co.msr + co.ctl.flag) ?_ hi (by rw [hk', hj', hk, hj]; exact hp) rfl
      rw [← hn]
      simp only [Cfg.msr, hc, SCtl.sz, SCtl.flag, hk', hk] at hsz ⊢
      omega
    | op _ h => generalize opChecks .. = cs at h; cases h
    | out _ hk _ _ _ _ _ _ _ _ _ _ => exact hp.1 _ _ (by rw [hk]; exact List.mem_cons_self ..)
    | cleanJump _ hf _ _ _ => exact hp.2 _ (List.mem_of_find?_eq_some hf)
    | release _ _ _ _ _ _ hr =>
      split at hr <;> simp [RelCode] at hr

private theorem kont_targets {x : CoreE.Ctx} {k : List CoreE.Frame} {sk : List SFrame} {js : List JInfo}
    (hl : Lowered cx ke T W) (hk : KontRel cx ke T W x k sk js vs) : FiniteTargets ke W sk js := by
  have target {b : BlockId} {base : Cfg} (hb : ∀ co, W b.toNat = some co → SameBase co base)
      (hp : FiniteTargets ke W base.sk base.joins) : FiniteMerges ke W b := by
    apply merge_target hl hb
    intro co as t _ hbase hi
    obtain ⟨_, hj, _, hsk⟩ := hbase
    exact finite_jump hl hi (by rw [hsk, hj]; exact hp)
  induction hk with
  | nil => simp [FiniteTargets]
  | @frame f sf _ _ _ _ _ hf _ _ _ ih =>
    refine ⟨fun b l hm => ?_, ih.2⟩
    rcases List.mem_cons.mp hm with rfl | h
    · cases f <;> simp [FrameRel] at hf
    · exact ih.1 _ _ h
  | outCase _ hb _ _ _ ih => exact ⟨by simpa using target hb ih, ih.2⟩
  | outJoin hj _ _ _ _ _ _ _ ih => exact ⟨by simpa using target hj.out ih, join_targets hj ih.2⟩

private theorem ret_info {rs : List EV} (m : Match cx ke T W eid σ s c fr vs) (he : s.ctl = .ret rs) :
    ∃ as vf, c.ctl = .ret as ∧ LRel (VAgree (Match.ctx σ s c fr)) rs as ∧
      KontRel cx ke T W (Match.ctx σ s c fr) s.kont c.sk c.joins vf := by
  have hc := m.ctl
  have hk := m.kont
  rw [he] at hc
  cases hs : c.ctl <;> rw [hs] at hc <;> simp only [CtlRel] at hc
  simp only [KontOk, hs] at hk
  obtain ⟨vf, _, h⟩ := hk
  exact ⟨_, vf, rfl, hc, h⟩

private theorem split_out {x : CoreE.Ctx} {k : List CoreE.Frame} {sk : List SFrame} {js : List JInfo}
    (hk : KontRel cx ke T W x k sk js vs) :
    (∀ b l rest, sk ≠ .out b l :: rest) ∨ ∃ b l, sk = [.out b l] := by
  cases hk with
  | nil => exact Or.inl (by simp)
  | @frame f sf _ _ _ _ _ hf _ _ _ =>
    left
    intro b l rest e
    cases e
    cases f <;> simp [FrameRel] at hf
  | outCase | outJoin => exact Or.inr ⟨_, _, rfl⟩

private theorem out_code {as l : List Atom} (m : Match cx ke T W eid σ s c fr vs)
    (hc : c.ctl = .ret as) (hk : c.sk = [.out b l]) :
    ∃ blk, ke.blocks[fr.block]? = some blk ∧ blk.stmts.toList.drop fr.pc = [] ∧
      ∃ args co rs, blk.edge = .jump ⟨b, args⟩ ∧ W b.toNat = some co ∧ co.ctl = .ret rs := by
  obtain ⟨blk, hb, hi⟩ := codeAt_first m.code (by simp [hc])
  refine ⟨blk, hb, ?_⟩
  generalize blk.stmts.toList.drop fr.pc = ss at hi ⊢
  generalize blk.edge = ed at hi ⊢
  cases hi with
  | silent hs _ => cases hs <;> simp_all
  | out _ hsk _ hw _ _ _ ho _ _ _ _ =>
    rw [hk] at hsk
    cases hsk
    exact ⟨rfl, _, _, _, rfl, hw, ho⟩
  | _ => simp_all

private theorem jump_lands {p : Program} {t : Target} {blk : Block} {fr' : CoreK.Frame}
    (hr : st.status = .run) (hs : st.stack = [fr]) (hb : fr.blk p = blk)
    (hend : blk.stmts.toList.drop fr.pc = []) (hed : blk.edge = .jump t)
    (he : tK p h (st, tr) = ({ st with stack := [fr'] }, tr)) :
    fr'.block = t.block.toNat ∧ fr'.pc = 0 := by
  have hn : ¬ fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp hend
  rw [tK_quiet hr (by simp [eventK, hr, hs, hb, hn, hed]) (by simp [waitsK, hr, hs, hb, hn, hed])] at he
  cases hd : (p.entry fr.entry).blocks[t.block.toNat]? <;> cases ha : evalAtoms fr.env t.args.toList <;>
    simp [step, hr, hs, hb, hn, execEdge, hed, goto, hd, ha, CoreK.State.stuck] at he
  subst fr'
  exact ⟨rfl, rfl⟩

private theorem sim_one_step {x : State × List Event} {y : CoreK.State × List Event}
    (hs : y.1.stack.length = 1)
    (hr : SimRel cx ke T W eid (tE cx.p cx.e h x) (tK (kprog cx es) h y)) :
    SimOne cx ke T W eid es h x y := by
  refine Or.inr ⟨0, hr, fun i hi => ?_⟩
  cases Nat.eq_zero_of_le_zero hi
  exact ⟨Or.inl rfl, fun _ => hs⟩

private theorem prepend_merge {fr' : CoreK.Frame}
    (hs : st.stack = [fr]) (he : tK (kprog cx es) h (st, tr) = ({ st with stack := [fr'] }, tr))
    (next : SimOne cx ke T W eid es h (s, tr) ({ st with stack := [fr'] }, tr)) :
    SimOne cx ke T W eid es h (s, tr) (st, tr) := by
  have len : st.stack.length = 1 := by simp [hs]
  rcases next with ⟨hr, _⟩ | ⟨k, hr, hp⟩
  · exact sim_one_step len (by rw [he]; exact hr)
  refine Or.inr ⟨k + 1, ?_, ?_⟩
  · rwa [iter, he]
  intro i hi
  cases i with
  | zero => exact ⟨Or.inl rfl, fun _ => len⟩
  | succ i =>
    rw [iter, he]
    exact hp i (Nat.le_of_succ_le_succ hi)

private theorem case_arity {rs : List EV} {arms : List (String × List EVar × Expr)} {k : List CoreE.Frame}
    (m : Match cx ke T W eid σ s c fr vs) (he : s.ctl = .ret rs) (hk : s.kont = .case arms :: k)
    (hn : ∀ b l rest, c.sk ≠ .out b l :: rest) : ∃ v, rs = [v] := by
  obtain ⟨as, _, hc, ha, hkr⟩ := ret_info m he
  obtain ⟨sk, hsk⟩ : ∃ sk, c.sk = .case arms :: sk := by
    rw [hk] at hkr
    generalize c.sk = full at hkr hn ⊢
    generalize c.joins = js at hkr
    cases hkr with
    | @frame _ sf _ _ _ _ _ hf _ _ _ =>
      cases sf <;> simp [FrameRel] at hf
      exact ⟨_, by rw [hf]⟩
    | outCase => exact absurd rfl (hn _ _ _)
  obtain ⟨blk, _, hi⟩ := codeAt_first m.code (by simp [hc])
  obtain ⟨a, rfl⟩ : ∃ a, as = [a] := by
    generalize blk.stmts.toList.drop fr.pc = ss at hi
    generalize blk.edge = ed at hi
    cases hi with
    | silent hs _ => cases hs <;> simp_all
    | case h _ _ _ _ _ _ =>
      rw [hc] at h
      exact ⟨_, SCtl.ret.inj h⟩
    | _ => simp_all
  cases ha with
  | cons _ tail => cases tail; exact ⟨_, rfl⟩

private def NonJoinRet (_ : LCx) (s : State) : Prop :=
  ∃ rs, s.ctl = .ret rs ∧ ∀ defs k, s.kont ≠ .join defs :: k

private theorem pop_ret : PopGoal NonJoinRet := by
  intro cx ke T W eid es h σ s tr c fr vs y H F m hs ht hr hsto he hn hp
  obtain ⟨rs, hc, nj⟩ := hp
  have quiet {f k} (hk : s.kont = f :: k) (hf : silentFrame f) :=
    step_silent_pop.1 cx ke T W eid es h σ s tr c fr vs y H F m hs ht hr hsto he hn ⟨rs, f, k, hc, hk, hf⟩
  have held := step_hold_pop.1 cx ke T W eid es h σ s tr c fr vs y H F m hs ht hr hsto he hn
  have move {f k} (hk : s.kont = f :: k) (hf : holdingFrame f) :=
    held (Or.inl ⟨rs, f, k, hc, hk, hf⟩)
  cases hk : s.kont with
  | nil => exact held (Or.inr ⟨rs, hc, hk⟩)
  | cons f k =>
    cases f with
    | values | op | seq | let_ => exact quiet hk trivial
    | scope | replace | fail | await => exact move hk trivial
    | jump _ _ rest | ret _ rest =>
      cases rest with
      | nil => exact move hk trivial
      | cons => exact quiet hk trivial
    | join => exact absurd hk (nj _ _)
    | case =>
      obtain ⟨v, rfl⟩ := case_arity m hc hk hn
      exact step_case_pop cx ke T W eid es h σ s tr c fr vs y H F m hs ht hr hsto he hn ⟨v, _, k, hc, hk⟩

private theorem merge_then_pop {as l : List Atom}
    (H : Setting cx ke T W eid es) (F : Fair (kprog cx es) h (st, tr))
    (he : s.status = .run) (hp : NonJoinRet cx s)
    (m : Match cx ke T W eid σ s c fr vs) (hs : st.stack = [fr])
    (hr : st.status = .run) (hsto : st.store = s.store)
    (hc : c.ctl = .ret as) (hk : c.sk = [.out b l]) (fin : FiniteMerges ke W b) :
    SimOne cx ke T W eid es h (s, tr) (st, tr) := by
  obtain ⟨rs, hret, nj⟩ := hp
  induction fin generalizing σ c fr vs st as l with
  | @step b _ ih =>
    obtain ⟨σ', c', fr', vs', hstep, m'⟩ :=
      step_merge cx ke T W eid es h σ s c fr vs st tr as b l H m hs hr he hc hk nj
    refine prepend_merge hs hstep ?_
    have F' := F.step
    rw [hstep] at F'
    obtain ⟨as', _, hc', _, hkr⟩ := ret_info m' hret
    rcases split_out hkr with hn | ⟨b', l', hk'⟩
    · exact pop_ret cx ke T W eid es h σ' s tr c' fr' vs' _ H F' m' rfl rfl hr hsto he hn ⟨rs, hret, nj⟩
    obtain ⟨blk, hb, hend, _, _, _, hed, hw, hco⟩ := out_code m hc hk
    have hblk : fr.blk (kprog cx es) = blk := by
      simp [CoreK.Frame.blk, Program.entry, m.entry, H.entry, hb]
    obtain ⟨hblock, hpc⟩ := jump_lands hr hs hblk hend hed hstep
    obtain ⟨_, hb', hend', _, _, _, hed', _⟩ := out_code m' hc' hk'
    rw [hblock] at hb'
    rw [hpc, List.drop_zero] at hend'
    exact ih hw hco hb' hend' hed' F' m' rfl hr hsto hc' hk'

private theorem sim_ret {rs : List EV} {y : CoreK.State × List Event}
    (H : Setting cx ke T W eid es) (F : Fair (kprog cx es) h y) (r : SimRel cx ke T W eid (s, tr) y)
    (he : s.status = .run) (hret : s.ctl = .ret rs) :
    SimOne cx ke T W eid es h (s, tr) y := by
  by_cases hj : ∃ defs k, s.kont = .join defs :: k
  · obtain ⟨defs, k, hk⟩ := hj
    exact step_join_pop cx ke T W eid es h _ _ H F r he ⟨rs, defs, k, hret, hk⟩
  have hp : NonJoinRet cx s := ⟨rs, hret, fun defs k e => hj ⟨defs, k, e⟩⟩
  obtain ⟨st, tr'⟩ := y
  obtain ⟨ht, hr, hsto, hm⟩ := r
  change tr = tr' at ht
  subst tr'
  obtain ⟨c, fr, hs, hm⟩ := hm he
  rcases hm with ⟨σ, vs, m⟩ | m
  · obtain ⟨as, _, hc, _, hkr⟩ := ret_info m hret
    rcases split_out hkr with hn | ⟨b, l, hk⟩
    · exact pop_ret cx ke T W eid es h σ s tr c fr vs _ H F m hs rfl (hr.symm.trans he) hsto.symm he hn hp
    · exact merge_then_pop H F he hp m hs (hr.symm.trans he) hsto.symm hc hk
        ((kont_targets H.lowered hkr).1 b l (by simp [hk]))
  · obtain ⟨_, _, _, _, _, _, hc, _⟩ := m.next
    rw [hret] at hc
    cases hc

/-- `gen` refuses a pending op, so no lowered code runs one. -/
private theorem step_pending : CaseGoal fun _ st => ∃ o args, st.ctl = .exec o args ∧ o.pending.isSome := by
  rintro cx ke T W eid es h ⟨st, tr⟩ y _ _ ⟨_, _, _, hm⟩ run ⟨o, args, he, pend⟩
  simp only at hm run he
  obtain ⟨c, fr, _, matched⟩ := hm run
  rcases matched with ⟨σ, vs, M⟩ | exit
  case inr =>
    obtain ⟨_, _, _, _, _, _, hnext, _⟩ := exit.next
    rw [he] at hnext
    cases hnext
  have ctl := M.ctl
  rw [he] at ctl
  cases hc : c.ctl with
  | exec o' l as =>
    rw [hc] at ctl
    obtain ⟨rfl, -⟩ := ctl
    obtain ⟨blk, -, hi⟩ := codeAt_first M.code (by simp [hc]) (by
      intro r l' as' eq
      rw [hc] at eq
      cases eq
      cases pend)
    have checks : opChecks cx o as = [] := by cases o <;> first | rfl | cases pend
    have hop := impl_exec hi hc
    rw [checks] at hop
    generalize List.drop fr.pc blk.stmts.toList = ss, blk.edge = ed at hop
    cases hop with
    | call hc' hce =>
      rw [hc] at hc'
      cases hc'
      cases o <;> first | (cases pend; done) | simp [EProgram.callOf] at hce
    | _ => simp_all only [SCtl.exec.injEq]; obtain ⟨rfl, -, -⟩ := hc; cases pend
  | _ => rw [hc] at ctl; contradiction

/-- Every running Core-E state not at a call steps as the simulation asks. -/
theorem step_single : CaseGoal fun _ st => ∀ o args, st.ctl = .exec o args → o.calls = false := by
  intro cx ke T W eid es h x y H F r he noCall
  obtain ⟨s, tr⟩ := x
  have applyCase {P : LCx → State → Prop} (goal : CaseGoal P) :=
    goal cx ke T W eid es h (s, tr) y H F r he
  cases hc : s.ctl with
  | eval e =>
    cases e with
    | atom => exact Or.inl (step_atom r he hc)
    | let_ => exact Or.inl (step_let r he hc)
    | seq => exact Or.inl (step_seq r he hc)
    | await => exact Or.inl (step_await r he hc)
    | fail => exact Or.inl (step_fail r he hc)
    | case | join | replace | scope => exact applyCase step_push_rest ⟨_, hc, by simp⟩
    | values xs =>
      cases xs with
      | nil => exact applyCase step_push_rest ⟨_, hc, by simp⟩
      | cons => exact Or.inl (step_values r he hc)
    | op _ xs =>
      cases xs with
      | nil => exact applyCase step_push_rest ⟨_, hc, by simp⟩
      | cons => exact Or.inl (step_op r he hc)
    | jump _ xs =>
      cases xs with
      | nil => exact applyCase step_hold_pop.2 (.inr ⟨_, hc⟩)
      | cons => exact Or.inl (step_jump r he hc)
    | ret xs =>
      cases xs with
      | nil => exact applyCase step_hold_pop.2 (.inl hc)
      | cons => exact Or.inl (step_ret r he hc)
  | ret => exact sim_ret H F r he hc
  | exec op args =>
    cases op with
    | direct | via => cases noCall _ _ hc
    | prim q =>
      cases hp : q.pre with
      | some pr => exact applyCase step_prim_pre ⟨q, args, pr, hc, hp⟩
      | none =>
        obtain ⟨_, _, hs, _⟩ := r.2.2.2 he
        exact sim_one_step (by rw [hs]; rfl) (step_prim H.lowered H.entry r he hc hp)
    | ask => exact applyCase step_ask ⟨_, args, hc⟩
    | row | rep | load | swapIn | swapOut | full | empty | view | make | field | borrow =>
      exact applyCase step_slot_op ⟨_, args, hc, trivial⟩
    | inst | value => exact applyCase step_pending ⟨_, args, hc, rfl⟩
  | park => exact applyCase step_park ⟨_, _, hc⟩
  | plan => exact applyCase step_plan ⟨_, _, _, hc⟩
  | clean todo next =>
    cases todo with
    | cons => exact applyCase step_release ⟨_, _, _, hc⟩
    | nil =>
      cases next with
      | ret => exact applyCase step_silent_pop.2 ⟨_, hc⟩
      | jump => exact applyCase step_clean_done (.inl ⟨_, _, hc⟩)
      | exit => exact applyCase step_clean_done (.inr ⟨_, _, _, _, hc⟩)

end CoreE
