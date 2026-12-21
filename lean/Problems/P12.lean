import Problems.Goals

namespace CoreE.Problems
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {blk : Block}

private theorem at_target (L : Lowered cx ke T W) (hw : W fr.block = some c) (hpc : fr.pc = 0) :
    ∃ b, ke.blocks[fr.block]? = some b ∧ Impl cx ke T W c (b.stmts.toList.drop fr.pc) b.edge := by
  rw [hpc]
  exact L.blocks _ _ hw

private theorem bind_fresh (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : ∀ todo n, c.ctl ≠ .clean todo n) {z : VarId} (hz : z ∉ c.live)
    (hin : ∀ b, ke.blocks[0]? = some b → z ∉ b.params.toList.map (·.1)) (v : Value) :
    Agrees cx ke T W eid σ st c { fr with env := Env.bind fr.env [z] [v] } vs := by
  have keep := keeps_bindK (x := Match.ctx σ st c fr) (ys := [z]) (ws := [v])
    (V := c.live) (n := st.tags) (vsE := vs) (by simpa using hz)
    (fun x _ ev he t ht => A.envTags x.toNat ev t he ht)
  refine { A with
    agree := Agree.keep keep A.agree (fun _ hv => hv) (fun _ _ _ ha => mem_live_gam ha)
    vals := ?_
    envSize := by simp [A.envSize]
    kont := ?_
    runCtx := ?_ }
  · intro a ha
    have hm : σ a.tag ∈ c.held.map (·.2) := by
      rw [← LRel.vars A.held]
      exact List.mem_map_of_mem (List.mem_map_of_mem ha)
    have hne : σ a.tag ≠ z := fun e => hz (e ▸ mem_live_held hm)
    simpa [evalAtom, Env.bind_one, Env.get_set_ne hne] using A.vals a ha
  · have hk := A.kont
    unfold KontOk at hk ⊢
    cases e : c.ctl <;> rw [e] at hk
    case clean todo n => exact absurd e (hc todo n)
    all_goals
      obtain ⟨vf, hvf, kr⟩ := hk
      exact ⟨vf, hvf, KontRel.keep keep kr (fun _ hm => mem_live_sk hm) hvf A.kontTags⟩
  · intro cv hcv
    obtain ⟨⟨b, hb, hm⟩, k, n, he, hv, hk⟩ := A.runCtx cv hcv
    have hne : cv ≠ z := fun e => hin b hb (e ▸ hm)
    exact ⟨⟨b, hb, hm⟩, k, n, he, by simpa [evalAtom, Env.bind_one, Env.get_set_ne hne] using hv, hk⟩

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
  have Az := bind_fresh A hreg hz
    (fun b0 h0 => (S.lowered.inputs _ _ _ hb h0).2.2.2 _ hzB _ (by simp)) v
  have Ay := bind_fresh Az hreg hy (by
    intro b0 h0
    have hne := (S.lowered.inputs _ _ _ hb h0).1 _ ht
    exact (S.lowered.inputs _ _ _ htb h0).2.1 (fun e => hne (UInt32.toNat_inj.mp e)) _ hym) v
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

private theorem eval_held {held : List HoldE} {env : Env}
    (hv : ∀ a ∈ held, evalAtom env (.var (σ a.tag)) = some a.val) :
    evalAtoms env (((held.map (·.tag)).map σ).map Atom.var) = some (held.map (·.val)) := by
  induction held with
  | nil => rfl
  | cons a rest ih =>
    simp [evalAtoms, -List.map_map, hv a (by simp), ih (fun b hb => hv b (List.mem_cons_of_mem _ hb))]

private theorem stopped (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = ks.status) (hv : evalAtom fr.env (.var y) = some v) (hpc : fr.pc = 0)
    (hw : W fr.block = some (exitBy cx c .stop [.var y] c.held)) (store : Store) :
    SimRel cx ke T W eid (exitAll cx.p cx.e { st with store } .stop v, tr)
      ({ ks with stack := [fr], store }, tr) := by
  have hcon : contract cx.p cx.e = cx.c := by
    unfold contract
    rw [show cx.p.sigma.contractOf cx.e.name = some cx.c from S.contract]
    rfl
  have hvals : evalAtoms fr.env [.var y] = some [v] := by simp [evalAtoms, hv]
  have code := at_target S.lowered hw hpc
  unfold exitBy at code
  unfold exitAll exitWith
  rw [hcon]
  cases hf : cx.c.final <;> simp only [hf, Bool.false_eq_true, ite_false, ite_true] at code ⊢
  · refine ⟨rfl, hs, rfl, fun _ =>
      ⟨exitCfg c (c.held.map (·.2)).reverse (.exit .stop [.var y] []), fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
    exact { toAgrees := { A with
              agree := by intro _ _ _ ha; simp [exitCfg] at ha
              kont := trivial
              labels := List.nodup_nil }
            code := Or.inl code
            ctl := ⟨exitAll_rel A.held, rfl, hvals, rfl, rfl⟩
            wellScoped := by intro _ he; cases he
            todo := fun _ _ h => by cases h; exact ⟨(todo_sublist A.unique (List.Sublist.refl _)).1, (todo_sublist A.unique (List.Sublist.refl _)).2, fun _ _ _ _ hn => by cases hn; dsimp only; rw [todo_tokens A.unique (List.Sublist.refl _)]; simpa using A.ledger⟩
            ctlTags := by simp [Ctl.evs] }
  · refine ⟨rfl, hs, rfl, fun _ =>
      ⟨exitCfg c [] (.exit .stop [.var y] (c.held.map (·.2))), fr, rfl, Or.inr ?_⟩⟩
    refine ⟨A.entry, code, .stop, [v], [], _, [.var y], c.held.map (·.2), rfl, rfl, hvals, rfl, ?_, ?_⟩
    · rw [← LRel.vars A.held, eval_held (fun a ha => (A.vals a ha).1)]
      simp [List.flatMap_map]
    · exact A.ledger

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

/-- The park edge can be followed by a silent context test. In that case the
intermediate observation already agrees with the result of the Core-E step. -/
private def ParkSteps (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg)
    (eid : Nat) (es : Array Entry) (h : THost) (x : State × List Event) (y : CoreK.State × List Event) : Prop :=
  SimRel cx ke T W eid x y ∨
    (obsY y = obsX x ∧ y.1.stack.length = 1 ∧ SimRel cx ke T W eid x (tK (kprog cx es) h y))

private theorem sim_park {x : State × List Event} {k : CoreK.State × List Event}
    (hlen : k.1.stack.length = 1)
    (step : ParkSteps cx ke T W eid es h (tE cx.p cx.e h x) (tK (kprog cx es) h k)) :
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

private theorem returned (L : Lowered cx ke T W) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret [.var y]) (hs : st.status = ks.status)
    (hv : VAgree (Match.ctx σ st c fr) { v } (.var y)) (hpc : fr.pc = 0) (hw : W fr.block = some c)
    (store : Store) :
    SimRel cx ke T W eid ({ st with ctl := .ret [{ v }], store }, tr) ({ ks with stack := [fr], store }, tr) := by
  refine ⟨rfl, hs, rfl, fun _ => ⟨c, fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
  exact { toAgrees := { A with }
          code := Or.inl (at_target L hw hpc)
          ctl := by rw [hc]; exact LRel.cons hv .nil
          wellScoped := by intro _ he; cases he
          todo := fun _ _ h => by cases h
          ctlTags := by simp [Ctl.evs, EV.Below] }

private theorem plan_cases (A : Agrees cx ke T W eid σ st c fr vs) :
    (planVar cx c = none ∧ planOf cx.p st = none) ∨
    ∃ cv s n, planVar cx c = some (cv, s) ∧
      ((planOf cx.p st = none ∧ evalAtom fr.env (.var cv) = some (.ctx .sync n)) ∨
       (planOf cx.p st = some (s, n) ∧ evalAtom fr.env (.var cv) = some (.ctx .run n))) := by
  cases hcv : c.ctxVar with
  | none => left; simp [planVar, hcv, planOf, A.noCtx hcv]
  | some cv =>
    obtain ⟨_, k, n, he, hv, hk⟩ := A.runCtx cv hcv
    cases hslot : cx.p.sigma.storageId? "rt.task_plan" with
    | none => left; simp [planVar, LCx.sig, planOf, hslot]
    | some i =>
      cases k with
      | run =>
        exact Or.inr ⟨cv, UInt32.ofNat i, n, by simp [planVar, LCx.sig, hslot, hcv, hk],
          Or.inr ⟨by simp [planOf, hslot, he], hv⟩⟩
      | sync =>
        have hno : planOf cx.p st = none := by simp [planOf, hslot, he]
        by_cases hr : ExecCtx.run ∈ cx.c.ctxs
        · exact Or.inr ⟨cv, UInt32.ofNat i, n, by simp [planVar, LCx.sig, hslot, hcv, hr], Or.inl ⟨hno, hv⟩⟩
        · exact Or.inl ⟨by simp [planVar, hr], hno⟩

private theorem impl_plan_ret {ss : List Stmt} {ed : Edge} {cv : VarId} {s : UInt32} {as : List Atom}
    (hi : Impl cx ke T W c ss ed) (hc : c.ctl = .plan cv s (.ret as)) :
    ss = [] ∧ ∃ i go t chk, ed = .case (.var cv)
      #[{ tag := "sync", binds := #[i], target := { block := go, args := #[] } },
        { tag := "run", binds := #[t], target := { block := chk, args := #[.var t] } }] ∧
      i ∉ c.live ∧ Params ke T go.toNat [] ∧ W go.toNat = some { c with ctl := .ret as } := by
  cases hi with
  | silent hs => cases hs <;> simp_all
  | plan he _ _ _ hi _ _ _ _ _ _ _ _ _ hp hw hgo _ _ =>
    rw [hc] at he
    cases he
    exact ⟨rfl, _, _, _, _, rfl, hi, hp, hw.trans (congrArg some hgo)⟩
  | _ => simp_all

/-- A contract may allow both contexts. The static check branches on the
context, but Core-E in sync(i) has already returned the resumed value. -/
private theorem sync_return (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret [.var y]) (hs : st.status = ks.status) (hrun : ks.status = .run)
    (hv : VAgree (Match.ctx σ st c fr) { v } (.var y))
    {cv : VarId} {s : UInt32} {n : Nat}
    (hw : W fr.block = some { c with ctl := .plan cv s (.ret [.var y]) })
    (hcv : evalAtom fr.env (.var cv) = some (.ctx .sync n)) (store : Store) :
    SimRel cx ke T W eid ({ st with ctl := .ret [{ v }], store }, tr)
      (tK (kprog cx es) h ({ ks with stack := [fr], store }, tr)) := by
  obtain ⟨b, hb, himpl⟩ := S.lowered.blocks _ _ hw
  obtain ⟨hss, i, go, t, chk, hed, hi, ⟨bg, hg, hps⟩, hgo⟩ := impl_plan_ret himpl rfl
  have hi' : i ∉ c.live := by simpa only [Cfg.live, hc, SCtl.vars, SPlanNext.vars] using hi
  have hyi : y ≠ i := by
    intro e
    apply hi'
    simp [Cfg.live, hc, SCtl.vars, mem_atomVars, e]
  have hib : #[i] ∈ b.edge.armBinds.toList := by simp [hed, Edge.armBinds]
  have Ai := bind_fresh A (by simp [hc]) hi'
    (fun b0 h0 => (S.lowered.inputs _ _ _ hb h0).2.2.2 _ hib _ (by simp)) (.int (Int64.ofNat n))
  let f : CoreK.Frame :=
    { fr with block := go.toNat, pc := 0, env := Env.bind fr.env [i] [.int (Int64.ofNat n)] }
  have Af : Agrees cx ke T W eid σ st c f vs := { Ai with }
  have hv' : VAgree (Match.ctx σ st c f) { v } (.var y) :=
    ⟨by simpa [Match.ctx, f, evalAtom, Env.bind_one, Env.get_set_ne hyi] using hv.1, hv.2⟩
  have hw' : W f.block = some c := by rw [← hc] at hgo; exact hgo
  have hblk : fr.blk (kprog cx es) = b := by simp [CoreK.Frame.blk, Program.entry, A.entry, S.entry, hb]
  have hsz : b.stmts.size = 0 := by simpa using congrArg List.length hss
  have stepK : tK (kprog cx es) h ({ ks with stack := [fr], store }, tr) =
      ({ ks with stack := [f], store }, tr) := by
    rw [tK_quiet (kp := kprog cx es) (st := { ks with stack := [fr], store }) hrun
      (by simp [eventK, hrun, hblk, hsz, hed]) (by simp [waitsK, hrun, hblk, hsz, hed])]
    simp [step, hrun, hblk, hsz, execEdge, hed, hcv, caseTag, findArm, takeArm, goto, Program.entry,
      A.entry, S.entry, hg, hps, evalAtoms, Env.bind, f]
  rw [stepK]
  exact returned S.lowered Af hc hs hv' rfl hw' store

private theorem resumed (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret [.var y]) (hs : st.status = ks.status) (hrun : ks.status = .run)
    (hv : VAgree (Match.ctx σ st c fr) { v } (.var y)) (hpc : fr.pc = 0)
    (hw : W fr.block = some (checkedCfg cx c (.ret [.var y]) c)) (store : Store) :
    ParkSteps cx ke T W eid es h (checked cx.p cx.e { st with store } (.ret [{ v }]), tr)
      ({ ks with stack := [fr], store }, tr) := by
  unfold checkedCfg at hw
  unfold checked
  rw [show planOf cx.p { st with store } = planOf cx.p st from rfl]
  rcases plan_cases A with ⟨hk, he⟩ | ⟨cv, s, n, hk, ⟨he, hcv⟩ | ⟨he, hcv⟩⟩
  · simp only [hk] at hw
    simp only [he, goOn]
    exact Or.inl (returned S.lowered A hc hs hv hpc hw store)
  · simp only [hk] at hw
    simp only [he, goOn]
    exact Or.inr ⟨Prod.ext hs.symm rfl, rfl, sync_return S A hc hs hrun hv hw hcv store⟩
  · simp only [hk] at hw
    simp only [he]
    have kont := A.kont
    simp only [KontOk, hc] at kont
    refine Or.inl ⟨rfl, hs, rfl, fun _ =>
      ⟨{ c with ctl := .plan cv s (.ret [.var y]) }, fr, rfl, Or.inl ⟨σ, vs, ?_⟩⟩⟩
    exact { toAgrees := { A with kont := kont }
            code := Or.inl (at_target S.lowered hw hpc)
            ctl := ⟨rfl, hcv, LRel.cons hv .nil⟩
            wellScoped := by intro _ e; cases e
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
      DeepImpl cx ke T W c l deep := by
  cases hi with
  | silent hs => cases hs <;> simp_all
  | park he _ hz hw ha hb hr hs hd =>
    rw [hc] at he
    cases he
    obtain ⟨x, hp, _, hx, htx⟩ := hr
    obtain ⟨y, hq, _, hy, hty⟩ := hs
    exact ⟨rfl, _, _, _, _, _, rfl, hz, hw, ha, hb, ⟨x, hp, hx, htx⟩, ⟨y, hq, hy, hty⟩, hd⟩
  | _ => simp_all

private theorem wake_check (cx : LCx) (es : Array Entry) (store : Store) :
    (kprog cx es).callPres.all (·.holds (kprog cx es) store []) = true ↔
      cx.p.sigma.callPres.find? (!·.holds cx.p.sigma store []) = none := by
  change cx.p.sigma.callPres.all (·.holds cx.p.sigma store []) = true ↔ _
  simp

theorem p12 : ParkGoal := by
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
  obtain ⟨hss, z, t₁, w, t₂, deep, hed, hz, hw, ha₁, ha₂, hresume, hstop, hd⟩ := impl_park hi hc
  have hkr : ks.status = .run := hs.symm.trans hrun
  have hblk : fr.blk (kprog cx es) = b := by simp [CoreK.Frame.blk, Program.entry, M.entry, S.entry, hb]
  have hpc : ¬fr.pc < b.stmts.size := by simpa using List.drop_eq_nil_iff.mp hss
  have hev : eventK (kprog cx es) ks = some (.park t.v) := by
    simp [eventK, hkr, hstack, hblk, hpc, hed, ht]
  have hwait : waitsK (kprog cx es) ks = true := by simp [waitsK, hkr, hstack, hblk, hpc, hed]
  apply sim_park (by simp [hstack])
  -- Both machines ask the host with the same pending event and keep the
  -- same trace, including when the host gives no answer.
  suffices both : ∀ inp tr', ParkSteps cx ke T W eid es h (stepE cx.p cx.e st inp, tr')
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
    exact Or.inl (stopped S A hs hv.1 hfp htarget store)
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
      exact resumed S A' rfl hs hkr hv hfp htarget store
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

end CoreE.Problems
