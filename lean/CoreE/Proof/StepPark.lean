/-
Theorem 2, step 3: a wait (`park`), and what follows the wake.
-/
module

public import CoreE.Proof.Lends
public import CoreE.Proof.Reply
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
  {fr : CoreK.Frame} {vs : List EVar} {blk : Block}

variable {ks : CoreK.State} {tr : List Event} {v : Value} {y : VarId}

private theorem deep_arm (S : Setting cx ke T W eid es) (A : Agrees cx ke T W eid σ st c fr vs)
    {a : Atom} {l : Loc} (hc : c.ctl = .park a l) (hs : st.status = ks.status)
    {pr : Pre} {r : UInt32} {t : Target} (hr : cx.p.failOf pr.fault = some r)
    (ha : t.args = #[]) (hp : Params ke T t.block.toNat [])
    (hw : W t.block.toNat = some { c with ctl := .exec (.ask r) l [.lit (.loc l)] }) (store : Store) :
    ∃ f, takeArm (kprog cx es) fr { tag := "deep", binds := #[], target := t } [] [] = .ok f ∧
      SimRel cx ke T W eid (CoreE.raise cx.p { st with store } pr, tr)
        ({ ks with stack := [f], store }, tr) := by
  obtain ⟨b, hb, hps⟩ := hp
  let f : CoreK.Frame := { fr with block := t.block.toNat, pc := 0 }
  have code := at_target (fr := f) S.lowered hw rfl
  refine ⟨f, by simp [takeArm, goto, Program.entry, A.entry, S.entry, ha, hb, hps, evalAtoms, Env.bind, f], ?_⟩
  simp only [CoreE.raise, hr]
  refine ⟨rfl, hs, rfl, fun _ =>
    ⟨{ c with ctl := .exec (.ask r) l [.lit (.loc l)] }, f, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
  have hk := A.kont
  simp only [KontOk, hc] at hk
  exact { toAgrees := { A with kont := hk }
          code := Or.inl code
          ctl := ⟨rfl, .cons ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h), fun _ _ => .inr rfl⟩ .nil⟩
          wellScoped := by intro _ he; cases he
          todo := fun _ _ h => by cases h
          ctlTags := by simp [Ctl.evs, EV.Below] }

private theorem impl_park {ss : List Stmt} {ed : Edge} {a : Atom} {l : Loc}
    (hi : Impl cx ke T W c ss ed) (hc : c.ctl = .park a l) :
    ss = [] ∧ ∃ z t₁ w t₂ deep, ed = .park a z t₁ w t₂ deep ∧
      z ∉ c.live ∧ w ∉ c.live ∧ t₁.args = #[.var z] ∧ t₂.args = #[.var w] ∧
      (∃ y, Params ke T t₁.block.toNat [y] ∧ y ∉ c.live ∧
        W t₁.block.toNat = some (checkedCfg cx { c.passed with ctl := .ret [.var y] }
          (.ret [.var y]) { c.passed with ctl := .ret [.var y] })) ∧
      (∃ y, Params ke T t₂.block.toNat [y] ∧ y ∉ c.live ∧
        W t₂.block.toNat = some (exitBy cx c.passed .stop [.var y] c.held)) ∧
      DeepImpl cx ke T W c l deep ∧ cx.c.ctxs = [.run] := by
  cases hi with
  | silent hs => cases hs <;> simp_all
  | park he _ hz hw ha hb hr hs hd hctx =>
    rw [hc] at he
    cases he
    obtain ⟨x, hp, _, hx, htx⟩ := hr
    obtain ⟨y, hq, _, hy, hty⟩ := hs
    exact ⟨rfl, _, _, _, _, _, rfl, hz, hw, ha, hb, ⟨x, hp, hx, htx⟩, ⟨y, hq, hy, hty⟩, hd, hctx⟩
  | _ => simp_all

private theorem wake_check (cx : LCx) (es : Array Entry) (store : Store) :
    (kprog cx es).callPres.all (·.holds (kprog cx es) store []) = true ↔
      cx.p.sigma.callPres.find? (!·.holds cx.p.sigma store []) = none := by
  change cx.p.sigma.callPres.all (·.holds cx.p.sigma store []) = true ↔ _
  simp

/-- A wait. -/
theorem step_park : CaseGoal fun _ st => ∃ t, st.ctl = .park t := by
  intro cx ke T W eid es h x k S _ R hrun hpark
  obtain ⟨st, tr⟩ := x
  obtain ⟨ks, ktr⟩ := k
  obtain ⟨t, he⟩ := hpark
  obtain ⟨htr, hs, hstore, hm⟩ := R
  simp only at hrun he htr hs hstore hm
  subst ktr
  obtain ⟨c, fr, hstack, hm⟩ := hm hrun
  rcases hm with ⟨σ, vs, M⟩ | E
  case inr =>
    obtain ⟨_, _, _, _, _, _, hnext, _⟩ := E.next
    rw [he] at hnext
    cases hnext
  obtain ⟨a, l, hc, ht⟩ : ∃ a l, c.ctl = .park a l ∧ evalAtom fr.env a = some t.v := by
    have rel := M.ctl
    rw [he] at rel
    cases e : c.ctl <;> rw [e] at rel <;> simp [CtlRel] at rel
    exact ⟨_, _, rfl, rel.1⟩
  obtain ⟨b, hb, hi⟩ := codeAt_first M.code (by simp [hc])
  obtain ⟨hss, z, t₁, w, t₂, deep, hed, hz, hw, ha₁, ha₂, hresume, hstop, hd, hctx⟩ := impl_park hi hc
  have hkr : ks.status = .run := hs.symm.trans hrun
  have hblk : fr.blk (kprog cx es) = b := by simp [CoreK.Frame.blk, Program.entry, M.entry, S.entry, hb]
  have hpc : ¬fr.pc < b.stmts.size := by simpa using List.drop_eq_nil_iff.mp hss
  have hev : eventK (kprog cx es) ks = some (.park t.v) := by
    simp [eventK, hkr, hstack, hblk, hpc, hed, ht]
  have hwait : waitsK (kprog cx es) ks = true := by simp [waitsK, hkr, hstack, hblk, hpc, hed]
  -- What either has read of slots does not count past the wait.
  have M' : Agrees cx ke T W eid σ { st with loans := [] } c { fr with loans := [] } vs :=
    { M.toAgrees with loans := rfl }
  have go : ∀ {z}, z ∉ c.live → z ∉ c.passed.live := fun h hz => h (passed_live hz)
  refine .inr (.soon (by simp [hstack]) ?_)
  -- Both machines ask the host with the same pending event and keep the
  -- same trace, including when the host gives no answer.
  suffices both : ∀ inp tr', SimRelSoon cx ke T W eid es h (stepE cx.p cx.e st inp, tr')
      (execEdge (kprog cx es) ks fr [] inp, tr') by
    simp [tE, tK, tstep, traced, hrun, hkr, he, eventE, waitsE, hev, hwait, step, hstack, hblk, hpc]
    exact both _ _
  intro inp tr'
  cases inp <;> simp only [stepE, hrun, he, execEdge, hblk, hed]
  case none =>
    exact Or.inl ⟨rfl, hs, hstore, fun _ => ⟨c, fr, hstack, Or.inl ⟨σ, vs, M⟩⟩⟩
  case reply =>
    exact Or.inl ⟨rfl, rfl, hstore, fun h => by cases h⟩
  case stop reason store =>
    rw [← he, ← hrun]
    obtain ⟨y, hp, hy, htarget⟩ := hstop
    obtain ⟨f, hf, hfb, hfp, A, _, hv⟩ := arm_lands_one S M'.passed (by simp [hc]) hb
      (by simp [hed, Edge.armBinds]) (by simp [hed, Edge.targets]) ha₂ hp (go hw) (go hy) "stop" reason
    rw [← hfb] at htarget
    simp only [hf]
    exact Or.inl (exit_all (st := { st with store, loans := [] }) (ks := { ks with stack := [f], store }) S { A with } hs rfl rfl
      (by simp) (by simp [evalAtoms, hv]) hfp htarget)
  case resume v store =>
    rw [← he, ← hrun]
    cases hfind : cx.p.sigma.callPres.find? (!·.holds cx.p.sigma store []) with
    | none =>
      obtain ⟨y, hp, hy, htarget⟩ := hresume
      obtain ⟨f, hf, hfb, hfp, A, _, hv⟩ := arm_lands_one S M'.passed (by simp [hc]) hb
        (by simp [hed, Edge.armBinds]) (by simp [hed, Edge.targets]) ha₁ hp (go hz) (go hy) "resume" v
      rw [← hfb] at htarget
      have kont := A.kont
      simp only [KontOk, hc] at kont
      have A' : Agrees cx ke T W eid σ { st with loans := [] } { c.passed with ctl := .ret [.var y] } f vs :=
        { A with kont := kont }
      simp only [(wake_check cx es store).mpr hfind, ite_true, hf]
      have top (tr) : (({ ks with stack := [f], store } : CoreK.State), tr) = single f store tr := by simp [single, hkr]
      rw [top]
      exact checked_soon (st := { st with store, loans := [] }) S { A' with } rfl hrun (.cons (.plain (c := c.passed) hv (go hy)) .nil)
        (by intro ev hm; cases List.mem_singleton.mp hm; intro t ht; cases ht) hfp htarget
    | some pr =>
      simp only [wake_check cx es store, hfind, reduceCtorEq, ite_false]
      cases deep with
      | none =>
        change cx.p.sigma.callPres = [] at hd
        simp [hd] at hfind
      | some d =>
        obtain ⟨pr', r, hpres, hr, _, ha, hp, htarget⟩ := hd
        change cx.p.sigma.callPres = [pr'] at hpres
        have hpr : pr = pr' := by simpa [hpres] using List.mem_of_find?_eq_some hfind
        subst pr'
        obtain ⟨f, hf, rel⟩ := deep_arm (tr := tr') S M' hc hs hr ha hp htarget store
        simp only [hf]
        exact Or.inl rel

end CoreE
