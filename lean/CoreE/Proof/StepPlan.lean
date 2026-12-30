/-
Theorem 2, step 3: the stop self-check of a task (`plan`).
-/
module

public import CoreE.Proof.Lends
public import CoreE.Proof.Exits
import all CoreK.Syntax
import all CoreK.Value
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
  {fr : CoreK.Frame} {vs : List EVar} {ks : CoreK.State} {tr : List Event}
  {evs : List EV} {as : List Atom}

variable {s : UInt32} {t : Nat} {cv z y pl : VarId} {n : PlanNext} {next : SPlanNext} {blk : Block}

private theorem load_plan (S : Setting cx ke T W eid es)
    (F : Fair (kprog cx es) h ({ ks with stack := [fr] }, tr)) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .plan cv s next) (hn : PlanRel (Match.ctx σ st c fr) n next)
    (tags : ∀ ev ∈ (Ctl.plan s t n).evs, ev.Below st.tags)
    (hrun : ks.status = .run) (hstore : st.store = ks.store)
    (hb : ke.blocks[fr.block]? = some blk) (hpc : fr.pc = 0)
    (hy : evalAtom fr.env (.var y) = some (.handle t))
    {sto : Storage} (hsto : cx.sig.storages[s.toNat]? = some sto) (hpre : sto.pres = [])
    (hss : blk.stmts = #[.load pl (slotTy cx.sig s) (opRef sto.name s sto.targs) #[.var y]]) (hpl : pl ∉ c.live) :
    let v := oldAt st.store (planKey s t)
    ∃ f, tK (kprog cx es) h ({ ks with stack := [fr] }, tr) =
        ({ ks with stack := [f] }, tr ++ [.load s [.handle t] v]) ∧
      f.block = fr.block ∧ ¬ f.pc < blk.stmts.size ∧
      Agrees cx ke T W eid σ { st with loans := st.loans ++ v.tokens } c f vs ∧
      PlanRel (Match.ctx σ st c f) n next ∧ evalAtom f.env (.var pl) = some v := by
  let v := oldAt st.store (planKey s t)
  have hm : Stmt.load pl (slotTy cx.sig s) (opRef sto.name s sto.targs) #[.var y] ∈ blk.stmts.toList := by simp [hss]
  have hp : pl.toNat < fr.env.size := by
    rw [A.envSize]
    exact (S.lowered.binds _ _ hb).2.1 _ hm
  obtain ⟨A', keep⟩ := bind_fresh A (by simp [hc]) (zs := [pl]) (by simpa using hpl)
    (fun b h0 z hz => List.mem_singleton.mp hz ▸ (S.lowered.inputs _ _ _ hb h0).2.2.1 _ hm) [v]
  let f : CoreK.Frame := { fr with pc := 1, env := Env.bind fr.env [pl] [v], loans := fr.loans ++ v.tokens }
  have hblk : fr.blk (kprog cx es) = blk := by simp [CoreK.Frame.blk, Program.entry, A.entry, S.entry, hb]
  have hstoK : (kprog cx es).storages[s.toNat]? = some sto := hsto
  have dead : fr.lends true #[.var y] [.handle t] [0] = true := F.guard hrun fun hg inp => by
    simp [step, hrun, hblk, hpc, hss, execStmt, opRef, hstoK, evalAtoms, hy, hpre, List.range_succ, hg, CoreK.State.stuck]
  refine ⟨f, ?_, rfl, by simp [f, hss], { A' with loans := congrArg (· ++ v.tokens) A.loans },
    hn.keep hc keep tags, Env.get_set_eq hp⟩
  simp [tK, tstep, traced, hrun, waitsK, eventK, hblk, hpc, hss, evalAtoms, hy, step, execStmt,
    opRef, hsto, hpre, hstore, f, v, planKey, oldAt, List.range_succ, dead]
  exact ⟨rfl, rfl⟩

/-- The first case is silent. After the load, the trace and status already
agree with Core-E because the last case is silent too. -/
private theorem three_steps {f₁ f₂ : CoreK.Frame} {tr' : List Event} (hlen : ks.stack.length = 1)
    (first : tK (kprog cx es) h (ks, tr) = ({ ks with stack := [f₁] }, tr))
    (load : tK (kprog cx es) h ({ ks with stack := [f₁] }, tr) = ({ ks with stack := [f₂] }, tr'))
    (last : ∃ f, tK (kprog cx es) h ({ ks with stack := [f₂] }, tr') = ({ ks with stack := [f] }, tr') ∧
      SimRel cx ke T W eid (tE cx.p cx.e h (st, tr)) ({ ks with stack := [f] }, tr')) :
    SimOne cx ke T W eid es h (st, tr) (ks, tr) :=
  have ⟨_, step, rel⟩ := last
  .inr (.prepend (fun _ => hlen) first (.inl rfl) (.prepend (fun _ => rfl) load
    (.inr (Prod.ext rel.2.1.symm rel.1.symm)) (.one (fun _ => rfl) (step ▸ rel))))

/-- The stop self-check of task `t`. -/
theorem step_plan : CaseGoal fun _ st => ∃ s t n, st.ctl = .plan s t n := by
  rintro cx ke T W eid es h ⟨st, tr⟩ ⟨ks, tr'⟩ S F ⟨htr, hs, hstore, hm⟩ hrun ⟨s, t, n, he⟩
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
    obtain ⟨f₁, ha, hb₁, hpc₁, A₁, keep, hv₁⟩ := arm_lands_one S M.toAgrees (by simp [hc]) hb
      (t := { block := chk, args := #[.var z] }) (by simp [hed, Edge.armBinds]) (by simp [hed, Edge.targets]) rfl
      ⟨b, hchk, by simp [hparams]⟩ hz hy "run" (.handle t)
    have hn₁ := hn.keep hc keep tags
    have first := case_step (h := h) (tr := tr) hkr hstack hblk hss hed hcv rfl rfl rfl ha
    rw [← hb₁] at hchk
    obtain ⟨f₂, load, hb₂, hpc₂, A₂, hn₂, hv₂⟩ :=
      load_plan (tr := tr) S (first ▸ F.step) A₁ hc hn₁ tags hkr hstore hchk hpc₁ hv₁ hsto hpre hload hpl
    apply three_steps (by simp [hstack]) first load
    rw [← hb₂] at hchk
    have hblk₂ : f₂.blk (kprog cx es) = b := by simp [CoreK.Frame.blk, Program.entry, A₂.entry, S.entry, hchk]
    have hend₂ : b.stmts.toList.drop f₂.pc = [] := by simpa using hpc₂
    cases hslot : st.store[planKey s t]? with
    | none =>
      simp only [oldAt, hslot] at hv₂
      replace A₂ : Agrees cx ke T W eid σ st c f₂ vs := by simpa [oldAt, hslot, Value.tokens] using A₂
      obtain ⟨bg, hbg, hpg⟩ := pg
      let f := { f₂ with block := go.toNat, pc := 0 }
      have hempty : takeArm (kprog cx es) f₂
          { tag := "Empty", binds := #[], target := { block := go, args := #[] } } [] [] = .ok f := by
        simp [takeArm, goto, Program.entry, A₂.entry, S.entry, hbg, hpg, evalAtoms, Env.bind, f]
      refine ⟨f, case_step (ks := { ks with stack := [f₂] }) hkr rfl hblk₂ hend₂ hedge hv₂ rfl rfl rfl hempty, ?_⟩
      simp [tE, tstep, traced, hrun, eventE, waitsE, stepE, he, hslot]
      have kont := A₂.kont
      simp only [KontOk, hc] at kont
      exact (go_rel (ks := { ks with stack := [f] }) S (fr := f) { A₂ with } hs hstore rfl kont hn₂ (by cases n <;> exact tags) hg
        (at_target S.lowered wg rfl)).1
    | some reason =>
      simp only [oldAt, hslot] at hv₂
      replace A₂ : Agrees cx ke T W eid σ { st with loans := st.loans ++ reason.tokens } c f₂ vs := by
        simpa [oldAt, hslot, Value.tokens] using A₂
      obtain ⟨f, hfull, hfb, hfp, Af, _, hv⟩ := arm_lands_one S A₂ (by simp [hc]) hchk
        (t := { block := halt, args := #[.var r] }) (by simp [hedge, Edge.armBinds]) (by simp [hedge, Edge.targets])
        rfl ph hr hyh "Full" reason
      refine ⟨f, case_step (ks := { ks with stack := [f₂] }) hkr rfl hblk₂ hend₂ hedge hv₂ rfl rfl rfl hfull, ?_⟩
      simp [tE, tstep, traced, hrun, eventE, waitsE, stepE, he, hslot]
      rw [← hfb] at wh
      have Astop : Agrees cx ke T W eid σ { st with loans := st.loans ++ reason.tokens } { c with runCtx := some cv } f vs :=
        { Af with kont := by simpa only [KontOk, hc, Match.ctx] using Af.kont }
      rw [← he, ← hrun]
      exact exit_all (v := reason) (ks := { ks with stack := [f] }) S Astop hs hstore rfl (by simp) (by simp [evalAtoms, hv]) hfp wh
  | _ => simp only [hc, reduceCtorEq] at *

end CoreE
