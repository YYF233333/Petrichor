/-
Theorem 2, step 3: a wait (`park`), and what follows the wake.
-/
import CoreE.Proof.Reply

namespace CoreE
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {blk : Block}

/-- The arm first binds its payload, then passes it to the block parameter.
Both writes preserve the variables the waiting frame still needs. -/
private theorem park_arm (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    {a : Atom} {l : String} (hc : c.ctl = .park a l) (hb : ke.blocks[fr.block]? = some blk)
    {z y : VarId} {t : Target} (hzB : #[z] ∈ blk.edge.armBinds.toList) (ht : t ∈ blk.edge.targets.toList)
    (hz : z ∉ c.live) (hy : y ∉ c.live) (ha : t.args = #[.var z]) (hp : Params ke T t.block.toNat [y])
    (tag : String) (v : Value) :
    ∃ f, takeArm (kprog cx es) fr { tag, binds := #[z], target := t } [v] [] = .ok f ∧
      f.block = t.block.toNat ∧ f.pc = 0 ∧ Agrees cx ke T W eid σ st c f vs ∧
      VAgree (Match.ctx σ st c f) { v } (.var y) := by
  obtain ⟨b, htb, hps⟩ := hp
  have hym : (y, T y) ∈ b.params.toList := by simp [hps]
  have hzv : z.toNat < fr.env.size := by
    rw [A.envSize]
    exact (S.lowered.binds _ _ hb).2.2 _ hzB _ (by simp)
  have hyv : y.toNat < fr.env.size := by
    rw [A.envSize]
    exact (S.lowered.binds _ _ htb).1 _ hym
  have hreg : ∀ todo n, c.ctl ≠ .clean todo n := by simp [hc]
  obtain ⟨Az, -⟩ := bind_fresh A hreg (zs := [z]) (by simpa using hz)
    (fun b0 h0 => by simpa using (S.lowered.inputs _ _ _ hb h0).2.2.2 _ hzB _ (by simp)) [v]
  obtain ⟨Ay, -⟩ := bind_fresh Az hreg (zs := [y]) (by simpa using hy) (by
    intro b0 h0
    have hne := (S.lowered.inputs _ _ _ hb h0).1 _ ht
    simpa using (S.lowered.inputs _ _ _ htb h0).2.1 (fun e => hne (UInt32.toNat_inj.mp e)) _ hym) [v]
  let f : CoreK.Frame :=
    { fr with block := t.block.toNat, pc := 0, env := Env.bind (Env.bind fr.env [z] [v]) [y] [v] }
  refine ⟨f, ?_, rfl, rfl, { Ay with }, ?_, ?_, ?_⟩
  · simp [takeArm, goto, Program.entry, A.entry, S.entry, htb, ha, hps, evalAtoms,
      evalAtom, Env.bind_one, Env.get_set_eq hzv, f]
  · have hsize : y.toNat < (Env.bind fr.env [z] [v]).size := by simpa using hyv
    exact Env.get_set_eq hsize
  · intro _ he
    cases he
  · intro x hx hm
    cases hx
    obtain ⟨s, hs, e⟩ := List.any_eq_true.mp hm
    exact absurd (mem_live_held (List.mem_map.mpr ⟨s, hs, beq_iff_eq.mp e⟩)) hy

variable {ks : CoreK.State} {tr : List Event} {v : Value} {y : VarId}

private theorem deep_arm (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    {a : Atom} {l : String} (hc : c.ctl = .park a l) (hs : st.status = ks.status)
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
          ctl := ⟨rfl, .cons ⟨rfl, by simp [ValRel]⟩ .nil⟩
          wellScoped := by intro _ he; cases he
          todo := fun _ _ h => by cases h
          ctlTags := by simp [Ctl.evs, EV.Below] }

private theorem impl_park {ss : List Stmt} {ed : Edge} {a : Atom} {l : String}
    (hi : Impl cx ke T W c ss ed) (hc : c.ctl = .park a l) :
    ss = [] ∧ ∃ z t₁ w t₂ deep, ed = .park a z t₁ w t₂ deep ∧
      z ∉ c.live ∧ w ∉ c.live ∧ t₁.args = #[.var z] ∧ t₂.args = #[.var w] ∧
      (∃ y, Params ke T t₁.block.toNat [y] ∧ y ∉ c.live ∧
        W t₁.block.toNat = some (checkedCfg cx { c with ctl := .ret [.var y] }
          (.ret [.var y]) { c with ctl := .ret [.var y] })) ∧
      (∃ y, Params ke T t₂.block.toNat [y] ∧ y ∉ c.live ∧
        W t₂.block.toNat = some (exitBy cx c .stop [.var y] c.held)) ∧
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
  intro cx ke T W eid es h x k S R hrun hpark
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
  apply sim_soon (by simp [hstack])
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
    obtain ⟨f, hf, hfb, hfp, A, hv⟩ := park_arm S M.toAgrees hc hb
      (by simp [hed, Edge.armBinds]) (by simp [hed, Edge.targets]) hw hy ha₂ hp "stop" reason
    rw [← hfb] at htarget
    simp only [hf]
    exact Or.inl (exit_all (st := { st with store }) (ks := { ks with stack := [f], store }) S { A with } hs rfl rfl
      (by simp) (by simp [evalAtoms, show evalAtom f.env (.var y) = some reason from hv.1]) hfp htarget)
  case resume v store =>
    rw [← he, ← hrun]
    cases hfind : cx.p.sigma.callPres.find? (!·.holds cx.p.sigma store []) with
    | none =>
      obtain ⟨y, hp, hy, htarget⟩ := hresume
      obtain ⟨f, hf, hfb, hfp, A, hv⟩ := park_arm S M.toAgrees hc hb
        (by simp [hed, Edge.armBinds]) (by simp [hed, Edge.targets]) hz hy ha₁ hp "resume" v
      rw [← hfb] at htarget
      have kont := A.kont
      simp only [KontOk, hc] at kont
      have A' : Agrees cx ke T W eid σ st { c with ctl := .ret [.var y] } f vs :=
        { A with kont := kont }
      simp only [(wake_check cx es store).mpr hfind, ite_true, hf]
      have top : ({ ks with stack := [f], store } : CoreK.State) = single store f := by simp [single, hkr]
      rw [top]
      exact checked_soon (st := { st with store }) S { A' with } rfl hrun (.cons hv .nil)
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
        obtain ⟨f, hf, rel⟩ := deep_arm (tr := tr') S M.toAgrees hc hs hr ha hp htarget store
        simp only [hf]
        exact Or.inl rel

end CoreE
