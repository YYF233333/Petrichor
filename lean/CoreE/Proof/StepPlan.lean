/-
Theorem 2, step 3: the stop self-check of a task (`plan`).
-/
import CoreE.Proof.Case

namespace CoreE
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {ks : CoreK.State} {tr : List Event}
  {evs : List EV} {as : List Atom}

/-- Stop and normal return both release the remaining holdings in reverse
order, or hand them on in their original order for a final entry. -/
private theorem exit_rel (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = ks.status) (hstore : st.store = ks.store)
    {k : ExitKind} {vals : List Value} {given : List UInt64} {rem : List HoldE} {rest : List (Nat × VarId)}
    (hvals : evalAtoms fr.env as = some vals)
    (hg : given = if k = .ok then ((exitOf cx .ok).map fun _ =>
      pickTokens vals (cx.sig.ownPos cx.c.outputs)).getD [] else [])
    (sub : rem.Sublist st.held) (hr : LRel (HoldRel σ) rem rest)
    (hp : fr.held.Perm (given ++ rem.flatMap (·.val.tokens)))
    (hpc : fr.pc = 0) (hw : W fr.block = some (exitBy cx c k as rest)) :
    SimRel cx ke T W eid (exitWith cx.p cx.e st rem k vals given, tr) ({ ks with stack := [fr] }, tr) := by
  have code := at_target S.lowered hw hpc
  unfold exitBy at code
  unfold exitWith
  rw [contract_eq S]
  cases hf : cx.c.final <;> simp only [hf, Bool.false_eq_true, ite_false, ite_true] at code ⊢
  · refine ⟨rfl, hs, hstore, fun _ =>
      ⟨exitCfg c (rest.map (·.2)).reverse (.exit k as []), fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
    exact { toAgrees := { A with
              agree := by intro _ _ _ ha; simp [exitCfg] at ha
              kont := trivial
              labels := List.nodup_nil }
            code := Or.inl code
            ctl := ⟨exitAll_rel hr, rfl, hvals, hg, rfl⟩
            wellScoped := by intro _ he; cases he
            todo := fun _ _ h => by cases h; exact ⟨(todo_sublist A.unique sub).1, (todo_sublist A.unique sub).2, fun _ _ _ _ hn => by cases hn; dsimp only; rw [todo_tokens A.unique sub]; simpa using hp⟩
            ctlTags := by simp [Ctl.evs] }
  · refine ⟨rfl, hs, hstore, fun _ =>
      ⟨exitCfg c [] (.exit k as (rest.map (·.2))), fr, rfl, Or.inr ?_⟩⟩
    refine ⟨A.entry, code, k, vals, given, _, as, rest.map (·.2), rfl, rfl, hvals, hg, ?_, hp⟩
    rw [← LRel.vars hr, eval_held (fun a ha => (A.vals a (sub.subset ha)).1)]
    simp [List.flatMap_map]

private theorem done_rel (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = ks.status) (hstore : st.store = ks.store)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as)
    {rest : List (Nat × VarId)} (ok : ReturnOk cx c as rest) (hpc : fr.pc = 0)
    (hw : W fr.block = some (exitBy cx c .ok as rest)) :
    SimRel cx ke T W eid (doReturn cx.p cx.e st evs, tr) ({ ks with stack := [fr] }, tr) := by
  obtain ⟨ex, hex⟩ := Option.isSome_iff_exists.mp ok.1
  obtain ⟨rem, ht, sub, hr, hp⟩ := take_results A hv (.refl _) A.held ok.2.1
  unfold doReturn
  rw [contract_eq S, show cx.c.exits.find? (·.kind == .ok) = some ex from hex]
  change takeAt st.held evs (cx.p.sigma.ownPos cx.c.outputs).toList = some rem at ht
  simp only [ht]
  exact exit_rel S A hs hstore (evalAtoms_of_lrel hv) (by simp [hex, LCx.sig]) sub hr
    (A.ledger.trans hp) hpc hw

variable {s : UInt32} {t : Nat} {cv z y pl : VarId} {n : PlanNext} {next : SPlanNext} {blk : Block}

private theorem go_rel (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = ks.status) (hstore : st.store = ks.store)
    (hc : c.ctl = .plan cv s next) (hn : PlanRel (Match.ctx σ st c fr) n next)
    (tags : ∀ ev ∈ (Ctl.plan s t n).evs, ev.Below st.tags)
    {co : Cfg} (hpc : fr.pc = 0) (hw : W fr.block = some co) (hg : PlanGo cx c next co) :
    SimRel cx ke T W eid (goOn cx.p cx.e st n, tr) ({ ks with stack := [fr] }, tr) := by
  have kont := A.kont
  simp only [KontOk, hc] at kont
  cases n <;> cases next <;> simp only [PlanRel] at hn <;> try contradiction
  case done.done =>
    obtain ⟨rest, ok, rfl⟩ := hg
    exact done_rel S A hs hstore hn ok hpc hw
  all_goals
    refine ⟨rfl, hs, hstore, fun _ => ⟨co, fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
    simp only [PlanGo] at hg
    subst co
    exact { toAgrees := { A with kont := kont }
            code := Or.inl (at_target S.lowered hw hpc)
            ctl := hn
            wellScoped := by intro _ he; cases he
            todo := fun _ _ h => by cases h
            ctlTags := tags }

private theorem plan_arm (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .plan cv s next) (hn : PlanRel (Match.ctx σ st c fr) n next)
    (tags : ∀ ev ∈ (Ctl.plan s t n).evs, ev.Below st.tags)
    (hb : ke.blocks[fr.block]? = some blk) {b : BlockId} (hzB : #[z] ∈ blk.edge.armBinds.toList)
    (ht : { block := b, args := #[.var z] } ∈ blk.edge.targets.toList)
    (hz : z ∉ c.live) (hy : y ∉ c.live) (hp : Params ke T b.toNat [y]) (tag : String) (v : Value) :
    ∃ f, takeArm (kprog cx es) fr
        { tag, binds := #[z], target := { block := b, args := #[.var z] } } [v] [] = .ok f ∧
      f.block = b.toNat ∧ f.pc = 0 ∧ Agrees cx ke T W eid σ st c f vs ∧
      PlanRel (Match.ctx σ st c f) n next ∧ evalAtom f.env (.var y) = some v := by
  obtain ⟨dest, hd, hps⟩ := hp
  have hym : (y, T y) ∈ dest.params.toList := by simp [hps]
  have hzv : z.toNat < fr.env.size := by
    rw [A.envSize]
    exact (S.lowered.binds _ _ hb).2.2 _ hzB _ (by simp)
  have hyv : y.toNat < (Env.bind fr.env [z] [v]).size := by
    simp only [Env.size_bind, A.envSize]
    exact (S.lowered.binds _ _ hd).1 _ hym
  obtain ⟨Az, nz⟩ := bind_plan A hc hn tags hz
    (fun b0 h0 => (S.lowered.inputs _ _ _ hb h0).2.2.2 _ hzB _ (by simp)) v
  obtain ⟨Ay, ny⟩ := bind_plan Az hc nz tags hy (by
    intro b0 h0
    have hne := (S.lowered.inputs _ _ _ hb h0).1 _ ht
    exact (S.lowered.inputs _ _ _ hd h0).2.1 (fun e => hne (UInt32.toNat_inj.mp e)) _ hym) v
  let f : CoreK.Frame :=
    { fr with block := b.toNat, pc := 0, env := Env.bind (Env.bind fr.env [z] [v]) [y] [v] }
  refine ⟨f, ?_, rfl, rfl, { Ay with }, ny, Env.get_set_eq hyv⟩
  simp [takeArm, goto, Program.entry, A.entry, S.entry, hd, hps, evalAtoms,
    evalAtom, Env.bind_one, Env.get_set_eq hzv, f]

private theorem case_step {p : Program} {a : Atom} {arms : Array Arm} {v : Value}
    {arm : Arm} {payload : List Value} {f : CoreK.Frame}
    (hrun : ks.status = .run) (hstack : ks.stack = [fr]) (hb : fr.blk p = blk)
    (hpc : ¬ fr.pc < blk.stmts.size) (hed : blk.edge = .case a arms) (hv : evalAtom fr.env a = some v)
    (ha : takeArm p fr arm payload [] = .ok f) (ht : caseTag v = some (arm.tag, payload))
    (hf : findArm arms arm.tag = some arm) :
    tK p h (ks, tr) = ({ ks with stack := [f] }, tr) := by
  rw [tK_quiet hrun (by simp [eventK, hrun, hstack, hb, hpc, hed])
    (by simp [waitsK, hrun, hstack, hb, hpc, hed])]
  simp [step, hrun, hstack, hb, hpc, execEdge, hed, hv, ht, hf, ha]

private theorem load_plan (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .plan cv s next) (hn : PlanRel (Match.ctx σ st c fr) n next)
    (tags : ∀ ev ∈ (Ctl.plan s t n).evs, ev.Below st.tags)
    (hrun : ks.status = .run) (hstore : st.store = ks.store)
    (hb : ke.blocks[fr.block]? = some blk) (hpc : fr.pc = 0)
    (hy : evalAtom fr.env (.var y) = some (.obj (UInt64.ofNat t)))
    {sto : Storage} (hsto : cx.sig.storages[s.toNat]? = some sto) (hpre : sto.pres = [])
    (hss : blk.stmts = #[.load pl (slotTy cx.sig s) (opRef sto.name s) #[.var y]]) (hpl : pl ∉ c.live) :
    let v := oldAt st.store (planKey s t)
    ∃ f, tK (kprog cx es) h ({ ks with stack := [fr] }, tr) =
        ({ ks with stack := [f] }, tr ++ [.load s [.obj (UInt64.ofNat t)] v]) ∧
      f.block = fr.block ∧ ¬ f.pc < blk.stmts.size ∧ Agrees cx ke T W eid σ st c f vs ∧
      PlanRel (Match.ctx σ st c f) n next ∧ evalAtom f.env (.var pl) = some v := by
  let v := oldAt st.store (planKey s t)
  have hm : Stmt.load pl (slotTy cx.sig s) (opRef sto.name s) #[.var y] ∈ blk.stmts.toList := by simp [hss]
  have hp : pl.toNat < fr.env.size := by
    rw [A.envSize]
    exact (S.lowered.binds _ _ hb).2.1 _ hm
  obtain ⟨A', hn'⟩ := bind_plan A hc hn tags hpl (fun b h0 => (S.lowered.inputs _ _ _ hb h0).2.2.1 _ hm) v
  let f : CoreK.Frame := { fr with pc := 1, env := Env.bind fr.env [pl] [v] }
  refine ⟨f, ?_, rfl, by simp [f, hss], { A' with }, hn', Env.get_set_eq hp⟩
  have hblk : fr.blk (kprog cx es) = blk := by simp [CoreK.Frame.blk, Program.entry, A.entry, S.entry, hb]
  simp [tK, tstep, traced, hrun, waitsK, eventK, hblk, hpc, hss, evalAtoms, hy, step, execStmt,
    opRef, hsto, hpre, hstore, f, v, planKey, oldAt]
  rfl

/-- The first case is silent. After the load, the trace and status already
agree with Core-E because the last case is silent too. -/
private theorem three_steps {f₁ f₂ : CoreK.Frame} {tr' : List Event}
    (hlen : ks.stack.length = 1)
    (first : tK (kprog cx es) h (ks, tr) = ({ ks with stack := [f₁] }, tr))
    (load : tK (kprog cx es) h ({ ks with stack := [f₁] }, tr) = ({ ks with stack := [f₂] }, tr'))
    (last : ∃ f, tK (kprog cx es) h ({ ks with stack := [f₂] }, tr') = ({ ks with stack := [f] }, tr') ∧
      SimRel cx ke T W eid (tE cx.p cx.e h (st, tr)) ({ ks with stack := [f] }, tr')) :
    SimOne cx ke T W eid es h (st, tr) (ks, tr) := by
  obtain ⟨f, step3, rel⟩ := last
  refine Or.inr ⟨2, by simp only [iter, first, load, step3]; exact rel, ?_⟩
  intro i hi
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
  · exact ⟨Or.inl rfl, fun _ => hlen⟩
  · simp only [iter, first]
    exact ⟨Or.inl rfl, fun _ => rfl⟩
  · simp only [iter, first, load]
    exact ⟨Or.inr (Prod.ext rel.2.1.symm rel.1.symm), fun _ => rfl⟩

/-- The stop self-check of task `t`. -/
theorem step_plan : CaseGoal fun _ st => ∃ s t n, st.ctl = .plan s t n := by
  rintro cx ke T W eid es h ⟨st, tr⟩ ⟨ks, tr'⟩ S ⟨htr, hs, hstore, hm⟩ hrun ⟨s, t, n, he⟩
  simp only at htr hs hstore hm hrun he
  subst tr'
  obtain ⟨c, fr, hstack, hm⟩ := hm hrun
  rcases hm with ⟨σ, vs, M⟩ | E
  case inr =>
    obtain ⟨_, _, _, _, _, _, hnext, _⟩ := E.next
    rw [he] at hnext
    cases hnext
  obtain ⟨cv, next, hc, hcv, hn⟩ : ∃ cv next, c.ctl = .plan cv s next ∧
      evalAtom fr.env (.var cv) = some (.ctx .run t) ∧ PlanRel (Match.ctx σ st c fr) n next := by
    have rel := M.ctl
    rw [he] at rel
    cases e : c.ctl <;> rw [e] at rel <;> simp [CtlRel] at rel
    obtain ⟨rfl, hcv, hn⟩ := rel
    exact ⟨_, _, rfl, hcv, hn⟩
  have tags := M.ctlTags
  rw [he] at tags
  obtain ⟨blk, hb, hi⟩ := codeAt_first M.code (by simp [hc])
  generalize hss : blk.stmts.toList.drop fr.pc = ss at hi
  generalize hed : blk.edge = ed at hi
  cases hi with
  | silent hstep => cases hstep <;> simp only [hc, reduceCtorEq] at *
  | @plan _ _ _ _ sto i z y pl r yh go chk halt b co heq _ hsto hpre _ hz hy hpl hr hyh
      hchk hparams hload hedge pg wg hg ph wh =>
    rw [hc] at heq
    cases heq
    have hkr := hs.symm.trans hrun
    have hblk : fr.blk (kprog cx es) = blk := by simp [CoreK.Frame.blk, Program.entry, M.entry, S.entry, hb]
    have hpc : ¬ fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp hss
    obtain ⟨f₁, ha, hb₁, hpc₁, A₁, hn₁, hv₁⟩ := plan_arm S M.toAgrees hc hn tags hb (b := chk)
      (by simp [hed, Edge.armBinds]) (by simp [hed, Edge.targets]) hz hy
      ⟨b, hchk, by simp [hparams]⟩ "run" (.obj (UInt64.ofNat t))
    have first := case_step (h := h) (tr := tr) hkr hstack hblk hpc hed hcv ha rfl rfl
    rw [← hb₁] at hchk
    obtain ⟨f₂, load, hb₂, hpc₂, A₂, hn₂, hv₂⟩ :=
      load_plan (tr := tr) S A₁ hc hn₁ tags hkr hstore hchk hpc₁ hv₁ hsto hpre hload hpl
    apply three_steps (by simp [hstack]) first load
    rw [← hb₂] at hchk
    have hblk₂ : f₂.blk (kprog cx es) = b := by simp [CoreK.Frame.blk, Program.entry, A₂.entry, S.entry, hchk]
    cases hslot : st.store[planKey s t]? with
    | none =>
      simp only [oldAt, hslot] at hv₂
      obtain ⟨bg, hbg, hpg⟩ := pg
      let f := { f₂ with block := go.toNat, pc := 0 }
      have hempty : takeArm (kprog cx es) f₂
          { tag := "Empty", binds := #[], target := { block := go, args := #[] } } [] [] = .ok f := by
        simp [takeArm, goto, Program.entry, A₂.entry, S.entry, hbg, hpg, evalAtoms, Env.bind, f]
      refine ⟨f, case_step (ks := { ks with stack := [f₂] }) hkr rfl hblk₂ hpc₂ hedge hv₂ hempty rfl rfl, ?_⟩
      simp [tE, tstep, traced, hrun, eventE, waitsE, stepE, he, hslot]
      exact go_rel S (fr := f) { A₂ with } hs hstore hc hn₂ tags rfl wg hg
    | some reason =>
      simp only [oldAt, hslot] at hv₂
      obtain ⟨f, hfull, hfb, hfp, Af, _, hv⟩ := plan_arm S A₂ hc hn₂ tags hchk
        (by simp [hedge, Edge.armBinds]) (by simp [hedge, Edge.targets]) hr hyh ph "Full" reason
      refine ⟨f, case_step (ks := { ks with stack := [f₂] }) hkr rfl hblk₂ hpc₂ hedge hv₂ hfull rfl rfl, ?_⟩
      simp [tE, tstep, traced, hrun, eventE, waitsE, stepE, he, hslot]
      rw [← hfb] at wh
      have Astop : Agrees cx ke T W eid σ st { c with runCtx := some cv } f vs :=
        { Af with kont := by simpa only [KontOk, hc, Match.ctx] using Af.kont }
      exact exit_rel S Astop hs hstore (as := [.var yh]) (by simp [evalAtoms, hv]) rfl
        (.refl _) Af.held Af.ledger hfp wh
  | _ => simp only [hc, reduceCtorEq] at *

end CoreE
