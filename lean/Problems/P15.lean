import Problems.P01

namespace CoreE.Problems
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg}
  {fr : CoreK.Frame} {vs : List EVar} {ks : CoreK.State} {tr : List Event}
  {evs : List EV} {as : List Atom}

/-- Filtering out a tag removes just its one holding, even if other holdings
carry the same object id. -/
private theorem split_tag {held : List HoldE} {a : HoldE} (ha : a ∈ held)
    (hu : (held.map HoldE.tag).Nodup) : held.Perm (a :: held.filter (·.tag != a.tag)) := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp ha
  have hp : (l ++ a :: r).Perm (a :: (l ++ r)) := List.perm_middle
  have hn := (List.nodup_cons.mp ((hp.map HoldE.tag).nodup hu)).1
  have hf : (l ++ r).filter (·.tag != a.tag) = l ++ r := by
    refine List.filter_eq_self.mpr fun b hb => bne_iff_ne.mpr fun e => ?_
    exact hn (List.mem_map.mpr ⟨b, hb, e⟩)
  rw [List.filter_append, List.filter_cons, ite_eq_right (by simp), ← List.filter_append, hf]
  exact hp

private theorem held_result (A : Agrees cx ke T W eid σ st c fr vs)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as)
    {a : HoldE} (ha : a ∈ st.held) {k : Nat} (hk : as[k]? = some (.var (σ a.tag))) :
    ∃ v, evs[k]? = some v ∧ v.tag = some a.tag ∧ v.v = a.val := by
  induction hv generalizing k with
  | nil => simp at hk
  | @cons v b _ _ hv _ ih =>
    cases k with
    | succ k => exact ih hk
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst b
      have hm := LRel.any_tag (t := a.tag) A.held (List.any_eq_true.mpr ⟨a, ha, by simp⟩)
      obtain ⟨t, ht, he, hh⟩ := hv.2.2 _ rfl hm
      obtain ⟨a', ha', rfl⟩ : ∃ a' ∈ st.held, a'.tag = t := by simpa [Match.ctx] using hh
      exact ⟨v, rfl, ht.trans (congrArg some (A.distinct a' ha' a ha he)),
        Option.some.inj (hv.1.symm.trans (A.vals a ha).1)⟩

/-- Follow the static takes in order. Each give position contributes the
tokens of the holding removed at that step. -/
private theorem take_results (A : Agrees cx ke T W eid σ st c fr vs)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as)
    {held : List HoldE} {hs rest : List (Nat × VarId)} {pos : List UInt32}
    (sub : held.Sublist st.held) (hr : LRel (HoldRel σ) held hs) (ht : takeS hs as pos = some rest) :
    ∃ rem, takeAt held evs pos = some rem ∧ rem.Sublist st.held ∧ LRel (HoldRel σ) rem rest ∧
      (held.flatMap (·.val.tokens)).Perm
        (pos.flatMap (fun k => ((evs.map EV.v)[k.toNat]?.map Value.tokens).getD []) ++
          rem.flatMap (·.val.tokens)) := by
  unfold takeS at ht
  unfold takeAt
  induction pos generalizing held hs with
  | nil =>
    simp at ht
    subst rest
    exact ⟨held, rfl, sub, hr, List.Perm.refl _⟩
  | cons k ks ih =>
    simp only [List.foldlM_cons] at ht ⊢
    match hk : as[k.toNat]? with
    | none | some (.lit _) => rw [hk] at ht; simp at ht
    | some (.var x) =>
      rw [hk] at ht
      by_cases hx : hs.any (·.2 == x)
      · simp only [hx, ite_true, Option.bind_eq_bind, Option.bind_some] at ht
        obtain ⟨a, ha, rfl⟩ := LRel.any_var hr hx
        obtain ⟨v, hvk, htag, hval⟩ := held_result A hv (sub.subset ha) hk
        have hm : held.any (·.tag == a.tag) = true := List.any_eq_true.mpr ⟨a, ha, by simp⟩
        have hd : Distinct σ held := fun _ hi _ hj => A.distinct _ (sub.subset hi) _ (sub.subset hj)
        obtain ⟨rem, hrem, hsub, hrel, hp⟩ :=
          ih (List.filter_sublist.trans sub) (takeTag_rel hr hd hm) ht
        refine ⟨rem, ?_, hsub, hrel, ?_⟩
        · simpa only [hvk, Option.bind_some, htag, takeTag, hm, ite_true, Option.bind_eq_bind] using hrem
        · have split := split_tag ha (A.unique.sublist (sub.map HoldE.tag))
          apply (split.flatMap_right (·.val.tokens)).trans
          rw [List.flatMap_cons, List.flatMap_cons, List.getElem?_map, hvk, Option.map_some,
            hval, Option.map_some, Option.getD_some, List.append_assoc]
          exact hp.append_left _
      · simp [hx] at ht

private theorem contract_eq (S : Setting cx ke T W eid es h) : contract cx.p cx.e = cx.c := by
  unfold contract
  rw [show cx.p.sigma.contractOf cx.e.name = some cx.c from S.contract]
  rfl

/-- The code at this position implements the configuration, including any
leading steps of the lowering that emit no instructions. -/
private def Direct (cx : LCx) (ke : Entry) (T : VarId → TyId) (W : Nat → Option Cfg)
    (c : Cfg) (fr : CoreK.Frame) : Prop :=
  ∃ b, ke.blocks[fr.block]? = some b ∧ Impl cx ke T W c (b.stmts.toList.drop fr.pc) b.edge

private theorem eval_held {held : List HoldE} {env : Env}
    (hv : ∀ a ∈ held, evalAtom env (.var (σ a.tag)) = some a.val) :
    evalAtoms env (((held.map (·.tag)).map σ).map Atom.var) = some (held.map (·.val)) := by
  induction held with
  | nil => rfl
  | cons a rest ih =>
    simp [evalAtoms, -List.map_map, hv a (by simp), ih (fun b hb => hv b (List.mem_cons_of_mem _ hb))]

/-- Fault and normal return both release the remaining holdings in reverse
order, or hand them on in their original order for a final entry. -/
private theorem exit_rel (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = ks.status) (hstore : st.store = ks.store)
    {k : ExitKind} {vals : List Value} {given : List UInt64} {rem : List HoldE} {rest : List (Nat × VarId)}
    (hvals : evalAtoms fr.env as = some vals)
    (hg : given = if k = .ok then ((exitOf cx .ok).map fun _ =>
      pickTokens vals (cx.sig.ownPos cx.c.outputs)).getD [] else [])
    (sub : rem.Sublist st.held) (hr : LRel (HoldRel σ) rem rest)
    (hp : fr.held.Perm (given ++ rem.flatMap (·.val.tokens)))
    (hstack : ks.stack = [fr]) (code : Direct cx ke T W (exitBy cx c k as rest) fr) :
    SimRel cx ke T W eid (exitWith cx.p cx.e st rem k vals given, tr) (ks, tr) ∧
      μE (exitWith cx.p cx.e st rem k vals given, tr) = kontSz st.kont := by
  unfold exitBy at code
  unfold exitWith
  rw [contract_eq S]
  cases hf : cx.c.final <;> simp only [hf, Bool.false_eq_true, ite_false, ite_true] at code ⊢
  all_goals refine ⟨?_, Nat.zero_add _⟩
  · refine ⟨rfl, hs, hstore, fun _ =>
      ⟨exitCfg c (rest.map (·.2)).reverse (.exit k as []), fr, hstack, Or.inl ⟨σ, vs, ?_⟩⟩⟩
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
      ⟨exitCfg c [] (.exit k as (rest.map (·.2))), fr, hstack, Or.inr ?_⟩⟩
    refine ⟨A.entry, code, k, vals, given, _, as, rest.map (·.2), rfl, rfl, hvals, hg, ?_, hp⟩
    rw [← LRel.vars hr, eval_held (fun a ha => (A.vals a (sub.subset ha)).1)]
    simp [List.flatMap_map]

private theorem done_rel (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = ks.status) (hstore : st.store = ks.store)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as)
    {rest : List (Nat × VarId)} (ok : ReturnOk cx c as rest) (hstack : ks.stack = [fr])
    (code : Direct cx ke T W (exitBy cx c .ok as rest) fr) :
    SimRel cx ke T W eid (doReturn cx.p cx.e st evs, tr) (ks, tr) ∧
      μE (doReturn cx.p cx.e st evs, tr) = kontSz st.kont := by
  obtain ⟨ex, hex⟩ := Option.isSome_iff_exists.mp ok.1
  obtain ⟨rem, ht, sub, hr, hp⟩ := take_results A hv (.refl _) A.held ok.2.1
  unfold doReturn
  rw [contract_eq S, show cx.c.exits.find? (·.kind == .ok) = some ex from hex]
  change takeAt st.held evs (cx.p.sigma.ownPos cx.c.outputs).toList = some rem at ht
  simp only [ht]
  exact exit_rel S A hs hstore (evalAtoms_of_lrel hv) (by simp [hex, LCx.sig]) sub hr
    (A.ledger.trans hp) hstack code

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

variable {s : UInt32} {t : Nat} {cv z : VarId} {n : PlanNext} {next : SPlanNext} {co : Cfg}

private def afterSize : PlanNext → Nat
  | .ret _ => 1
  | .park _ => 2
  | .done _ => 0

private theorem go_rel (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = ks.status) (hstore : st.store = ks.store) (hstack : ks.stack = [fr])
    (hk : KontOk cx ke T W (Match.ctx σ st c fr) st.kont { c with ctl := .ret [] } vs)
    (hn : PlanRel (Match.ctx σ st c fr) n next)
    (tags : ∀ ev ∈ (Ctl.plan 0 0 n).evs, ev.Below st.tags)
    (hg : PlanGo cx c next co) (code : Direct cx ke T W co fr) :
    SimRel cx ke T W eid (goOn cx.p cx.e st n, tr) (ks, tr) ∧
      μE (goOn cx.p cx.e st n, tr) = afterSize n + kontSz st.kont := by
  cases n <;> cases next <;> simp only [PlanRel] at hn <;> try contradiction
  case done.done =>
    obtain ⟨rest, ok, rfl⟩ := hg
    rw [afterSize, Nat.zero_add]
    exact done_rel S A hs hstore hn ok hstack code
  all_goals
    refine ⟨⟨rfl, hs, hstore, fun _ => ⟨co, fr, hstack, Or.inl ⟨σ, vs, ?_⟩⟩⟩, rfl⟩
    simp only [PlanGo] at hg
    subst co
    exact { toAgrees := { A with kont := hk }
            code := Or.inl code
            ctl := hn
            wellScoped := by intro _ he; cases he
            todo := fun _ _ h => by cases h
            ctlTags := tags }

/-- The sync arm writes a fresh variable, preserving the results and the continuation. -/
private theorem bind_plan (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .plan cv s next) (hn : PlanRel (Match.ctx σ st c fr) n next)
    (tags : ∀ ev ∈ (Ctl.plan 0 0 n).evs, ev.Below st.tags)
    (hz : z ∉ c.live) (hin : ∀ b, ke.blocks[0]? = some b → z ∉ b.params.toList.map (·.1)) (v : Value) :
    let f := { fr with env := Env.bind fr.env [z] [v] }
    Agrees cx ke T W eid σ st c f vs ∧ PlanRel (Match.ctx σ st c f) n next := by
  have keep := keeps_bindK (x := Match.ctx σ st c fr) (ys := [z]) (ws := [v])
    (V := c.live) (n := st.tags) (vsE := vs) (by simpa using hz)
    (fun x _ ev he t ht => A.envTags x.toNat ev t he ht)
  refine ⟨{ A with
    agree := Agree.keep keep A.agree (fun _ hv => hv) (fun _ _ _ ha => mem_live_gam ha)
    vals := ?_
    envSize := by simp [A.envSize]
    kont := ?_
    runCtx := ?_ }, ?_⟩
  · intro a ha
    have hm : σ a.tag ∈ c.held.map (·.2) := by
      rw [← LRel.vars A.held]
      exact List.mem_map_of_mem (List.mem_map_of_mem ha)
    have hne : σ a.tag ≠ z := fun e => hz (e ▸ mem_live_held hm)
    simpa [evalAtom, Env.bind_one, Env.get_set_ne hne] using A.vals a ha
  · have hk := A.kont
    simp only [KontOk, hc] at hk ⊢
    obtain ⟨vf, hvf, kr⟩ := hk
    exact ⟨vf, hvf, KontRel.keep keep kr (fun _ hm => mem_live_sk hm) hvf A.kontTags⟩
  · intro x hx
    obtain ⟨⟨b, hb, hm⟩, k, i, he, hv, hk⟩ := A.runCtx x hx
    have hne : x ≠ z := fun e => hin b hb (e ▸ hm)
    exact ⟨⟨b, hb, hm⟩, k, i, he, by simpa [evalAtom, Env.bind_one, Env.get_set_ne hne] using hv, hk⟩
  · have live : ∀ x ∈ next.vars, x ∈ c.live := by
      intro x hx
      simp [Cfg.live, hc, SCtl.vars, hx]
    cases n <;> cases next <;> simp only [PlanRel] at hn ⊢ <;> try contradiction
    · exact LRel.keep keep hn live tags
    · exact keep.agree _ _ (fun x hx => live x (mem_atomVars.mpr (by simp [hx]))) (tags _ (by simp [Ctl.evs])) hn
    · exact LRel.keep keep hn live tags

private theorem impl_plan {ss : List Stmt} {ed : Edge}
    (hi : Impl cx ke T W c ss ed) (hc : c.ctl = .plan cv s next) :
    ss = [] ∧ ∃ i go r chk co, ed = .case (.var cv)
      #[{ tag := "sync", binds := #[i], target := { block := go, args := #[] } },
        { tag := "run", binds := #[r], target := { block := chk, args := #[.var r] } }] ∧
      i ∉ c.live ∧ Params ke T go.toNat [] ∧ W go.toNat = some co ∧ PlanGo cx c next co := by
  cases hi with
  | silent hs => cases hs <;> simp_all
  | plan he _ _ _ hi _ _ _ _ _ _ _ _ _ hp hw hgo _ _ =>
    rw [hc] at he
    cases he
    exact ⟨rfl, _, _, _, _, _, rfl, hi, hp, hw, hgo⟩
  | _ => simp_all

private theorem sync_go (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = ks.status) (hstore : st.store = ks.store) (hstack : ks.stack = [fr])
    (hrun : ks.status = .run) (hc : c.ctl = .plan cv s next)
    (hn : PlanRel (Match.ctx σ st c fr) n next) (tags : ∀ ev ∈ (Ctl.plan 0 0 n).evs, ev.Below st.tags)
    (code : Direct cx ke T W c fr) (hcv : evalAtom fr.env (.var cv) = some (.ctx .sync t)) :
    SimRel cx ke T W eid (goOn cx.p cx.e st n, tr) (tK (kprog cx es) h (ks, tr)) := by
  obtain ⟨b, hb, hi⟩ := code
  obtain ⟨hss, i, go, _, _, co, hed, hz, ⟨bg, hg, hps⟩, hw, hgo⟩ := impl_plan hi hc
  have hib : #[i] ∈ b.edge.armBinds.toList := by simp [hed, Edge.armBinds]
  obtain ⟨Ai, hn'⟩ := bind_plan A hc hn tags hz
    (fun b0 h0 => (S.lowered.inputs _ _ _ hb h0).2.2.2 _ hib _ (by simp)) (.int (Int64.ofNat t))
  let f : CoreK.Frame :=
    { fr with block := go.toNat, pc := 0, env := Env.bind fr.env [i] [.int (Int64.ofNat t)] }
  have Af : Agrees cx ke T W eid σ st c f vs := { Ai with }
  have hblk : fr.blk (kprog cx es) = b := by simp [CoreK.Frame.blk, Program.entry, A.entry, S.entry, hb]
  have hpc : ¬ fr.pc < b.stmts.size := by simpa using List.drop_eq_nil_iff.mp hss
  have stepK : tK (kprog cx es) h (ks, tr) = ({ ks with stack := [f] }, tr) := by
    rw [tK_quiet hrun (by simp [eventK, hrun, hstack, hblk, hpc, hed])
      (by simp [waitsK, hrun, hstack, hblk, hpc, hed])]
    simp [step, hrun, hstack, hblk, hpc, execEdge, hed, hcv, caseTag, findArm, takeArm, goto, Program.entry,
      A.entry, S.entry, hg, hps, evalAtoms, Env.bind, f]
  rw [stepK]
  have hk := Af.kont
  simp only [KontOk, hc] at hk
  have code' : Direct cx ke T W co f := S.lowered.blocks _ _ hw
  exact (go_rel (ks := { ks with stack := [f] }) S Af hs hstore rfl hk hn' tags hgo code').1

/-- The static check can be present even in a synchronous run. Only that
case needs a Core-K step to reach the code for the continuation. -/
private theorem checked_step {src : State}
    (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = ks.status) (hstore : st.store = ks.store) (hstack : ks.stack = [fr])
    (hrun : ks.status = .run)
    (hk : KontOk cx ke T W (Match.ctx σ st c fr) st.kont { c with ctl := .ret [] } vs)
    (hn : PlanRel (Match.ctx σ st c fr) n next) (tags : ∀ ev ∈ (Ctl.plan 0 0 n).evs, ev.Below st.tags)
    (hg : PlanGo cx c next co) (code : Direct cx ke T W (checkedCfg cx c next co) fr)
    (he : tE cx.p cx.e h (src, tr) = (checked cx.p cx.e st n, tr))
    (hlt : afterSize n + kontSz st.kont < μE (src, tr)) :
    SimOne cx ke T W eid es h (src, tr) (ks, tr) := by
  unfold checkedCfg at code
  rcases plan_cases A with ⟨hp, hno⟩ | ⟨cv, s, t, hp, yes⟩
  · simp only [hp] at code
    left
    simp only [he, checked, hno]
    obtain ⟨rel, size⟩ := go_rel (tr := tr) S A hs hstore hstack hk hn tags hg code
    exact ⟨rel, size ▸ hlt⟩
  · simp only [hp] at code
    let cp := { c with ctl := .plan cv s next }
    have Ap : Agrees cx ke T W eid σ st cp fr vs := { A with kont := hk }
    rcases yes with ⟨hno, hcv⟩ | ⟨hplan, hcv⟩
    · refine Or.inr ⟨0, ?_, ?_⟩
      · simp only [he, checked, hno]
        exact sync_go S Ap hs hstore hstack hrun rfl hn tags code hcv
      · intro i hi
        obtain rfl := Nat.eq_zero_of_le_zero hi
        exact ⟨Or.inl rfl, fun _ => by simp [iter, hstack]⟩
    · left
      simp only [he, checked, hplan]
      refine ⟨⟨rfl, hs, hstore, fun _ => ⟨cp, fr, hstack, Or.inl ⟨σ, vs, ?_⟩⟩⟩, ?_⟩
      · exact { toAgrees := { Ap with }
                code := Or.inl code
                ctl := ⟨rfl, hcv, hn⟩
                wellScoped := by intro _ he'; cases he'
                todo := fun _ _ h => by cases h
                ctlTags := by cases n <;> exact tags }
      · simp only [μE, Ctl.sz] at hlt ⊢
        omega

/-! Scope exit and jumps change levels. Replacement also changes order.
Neither operation changes a holding's tag, value or type. -/

private def content (a : HoldE) : HoldE := { a with level := 0 }

private theorem move_holds (A : Agrees cx ke T W eid σ st c fr vs)
    {he : List HoldE} {hs : List (Nat × VarId)}
    (hr : LRel (HoldRel σ) he hs) (perm : (st.held.map content).Perm (he.map content)) :
    let st' := { st with held := he }
    let c' := { c with held := hs }
    Agrees cx ke T W eid σ st' c' fr vs ∧
      ∀ v a, VAgree (Match.ctx σ st c fr) v a → VAgree (Match.ctx σ st' c' fr) v a := by
  have pt : (st.held.map HoldE.tag).Perm (he.map HoldE.tag) := by
    simpa only [List.map_map, Function.comp_def, content] using perm.map HoldE.tag
  have pv : (c.held.map Prod.snd).Perm (hs.map Prod.snd) := by
    rw [← LRel.vars A.held, ← LRel.vars hr]
    exact pt.map σ
  have src (a : HoldE) (ha : a ∈ he) : ∃ b ∈ st.held, content b = content a :=
    List.mem_map.mp (perm.mem_iff.mpr (List.mem_map_of_mem ha))
  let x := Match.ctx σ st c fr
  let y := Match.ctx σ { st with held := he } { c with held := hs } fr
  have val : ∀ v a, VAgree x v a → VAgree y v a := by
    have ht (t : Nat) : he.any (·.tag == t) = st.held.any (·.tag == t) := by
      simpa only [List.any_map, Function.comp_def] using pt.symm.any_eq (f := (· == t))
    have hv (z : VarId) : hs.any (·.2 == z) = c.held.any (·.2 == z) := by
      simpa only [List.any_map, Function.comp_def] using pv.symm.any_eq (f := (· == z))
    intro v a r
    simpa only [x, y, VAgree, Match.ctx, ValRel, ht, hv] using r
  have keep (V : List VarId) : Keeps x y V st.tags vs :=
    ⟨fun v a _ _ => val v a, fun _ _ => rfl, fun v _ ev g t => A.envTags v.toNat ev t g⟩
  have kr {sk js vf} (sub : ∀ v ∈ vf, v ∈ vs) (k : KontRel cx ke T W x st.kont sk js vf) :
      KontRel cx ke T W y st.kont sk js vf :=
    KontRel.keep (keep _) k (fun _ h => h) sub A.kontTags
  refine ⟨{ A with
    agree := Agree.keep (keep _) A.agree (fun _ h => h) (fun _ _ _ g => mem_live_gam g)
    held := hr
    distinct := ?_
    unique := pt.nodup A.unique
    vals := ?_
    ledger := A.ledger.trans ?_
    tags := ?_
    kont := ?_ }, val⟩
  · intro a ha b hb
    obtain ⟨u, hu, eu⟩ := src a ha
    obtain ⟨v, hv, ev⟩ := src b hb
    change σ (content a).tag = σ (content b).tag → (content a).tag = (content b).tag
    rw [← eu, ← ev]
    exact A.distinct u hu v hv
  · intro a ha
    obtain ⟨b, hb, e⟩ := src a ha
    have g := A.vals b hb
    change evalAtom fr.env (.var (σ (content b).tag)) = some (content b).val ∧
      T (σ (content b).tag) = (content b).ty at g
    rw [e] at g
    exact g
  · simpa only [List.flatMap_map, Function.comp_def, content] using perm.flatMap_right (·.val.tokens)
  · intro a ha
    obtain ⟨b, hb, e⟩ := src a ha
    change (content a).tag < st.tags
    rw [← e]
    exact A.tags b hb
  · have k := A.kont
    change KontOk cx ke T W y st.kont { c with held := hs } vs
    simp only [KontOk] at k ⊢
    split at k
    · obtain ⟨d, k, b, l, js, r, vf, e, hm, ej, sub, K, J⟩ := k
      exact ⟨d, k, b, l, js, r, vf, e, hm, ej, sub, kr sub K, J⟩
    · trivial
    · obtain ⟨vf, sub, K⟩ := k
      exact ⟨vf, sub, kr sub K⟩

private theorem leave_content (l : List HoldE) (d : Nat) (keep : List Nat) :
    (l.map content).Perm ((leaveTo l d keep).1.map content) := by
  apply List.Perm.of_eq
  simp only [leaveTo, List.map_map]
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply]
  split <;> rfl

private theorem keep_tag (A : Agrees cx ke T W eid σ st c fr vs)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as) {a : HoldE} (ha : a ∈ st.held) :
    a.tag ∈ tagsOf evs ↔ Atom.var (σ a.tag) ∈ as := by
  have hm : st.held.any (·.tag == a.tag) = true := List.any_eq_true.mpr ⟨a, ha, by simp⟩
  induction hv with
  | nil => simp [tagsOf]
  | @cons v b vs bs h _ ih =>
    have eq : v.tag = some a.tag ↔ b = .var (σ a.tag) := by
      refine ⟨fun e => h.2.1 _ e hm, fun e => ?_⟩
      obtain ⟨t, ht, he, hh⟩ := h.2.2 _ e (LRel.any_tag A.held hm)
      obtain ⟨u, hu, rfl⟩ : ∃ u ∈ st.held, u.tag = t := by simpa [Match.ctx] using hh
      exact ht.trans (congrArg some (A.distinct u hu a ha he))
    simp [tagsOf, List.mem_filterMap, or_and_right, exists_or] at ih ⊢
    exact or_congr (eq.trans eq_comm) ih

/-- Agreement of the keep sets is needed only at tags in the holding list. -/
private theorem leave_rel (A : Agrees cx ke T W eid σ st c fr vs)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as) (d : Nat) {keep : List VarId}
    (hk : ∀ a ∈ st.held, σ a.tag ∈ keep ↔ Atom.var (σ a.tag) ∈ as) :
    LRel (HoldRel σ) (leaveTo st.held d (tagsOf evs)).1 (leaveToS c.held d keep).1 ∧
      (leaveTo st.held d (tagsOf evs)).2.map σ = (leaveToS c.held d keep).2 := by
  have rel : LRel (HoldRel σ) (leaveTo st.held d (tagsOf evs)).1 (leaveToS c.held d keep).1 := by
    have r := A.held.imp (R' := fun a b => a ∈ st.held ∧ HoldRel σ a b) fun _ m _ _ e => ⟨m, e⟩
    unfold leaveTo leaveToS
    refine LRel.map (fun a b e => ?_) r
    obtain ⟨hm, hl, he⟩ := e
    have eq : (tagsOf evs).contains a.tag = keep.contains b.2 := by
      rw [← he, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem,
        keep_tag A hv hm, hk a hm]
    simp only [eq, hl]
    split
    · exact ⟨rfl, he⟩
    · exact ⟨hl, he⟩
  refine ⟨rel, ?_⟩
  have todo := LRel.filter (p := fun a : HoldE => decide (d < a.level))
    (q := fun b : Nat × VarId => decide (d < b.1)) (fun _ _ e => by simp [e.1]) rel
  unfold leaveTo leaveToS
  rw [List.map_reverse]
  exact congrArg List.reverse (LRel.vars todo)

private theorem replace_content {l : List HoldE} {hn ho : HoldE}
    (hu : (l.map HoldE.tag).Nodup) (hnm : hn ∈ l) (hom : ho ∈ l) (hne : ho.tag ≠ hn.tag) :
    (l.map content).Perm ((replaceHeldE l hn.tag ho.tag hn ho).map content) := by
  let rest := l.filter (·.tag != hn.tag)
  let put (a : HoldE) := if a.tag == ho.tag then { hn with level := ho.level } else a
  have hp := split_tag hnm hu
  have hrest : ho ∈ rest := List.mem_filter.mpr ⟨hom, bne_iff_ne.mpr hne⟩
  have hq := split_tag hrest (hu.sublist (List.filter_sublist.map HoldE.tag))
  let tail := rest.filter (·.tag != ho.tag)
  have ht : (tail.map put).map content = tail.map content := by
    rw [List.map_map]
    refine List.map_congr_left fun a ha => ?_
    have hne' := bne_iff_ne.mp (List.mem_filter.mp ha).2
    simp [put, hne']
  have mid : ((rest.map put).map content).Perm (content hn :: tail.map content) := by
    rw [← ht]
    simpa only [List.map_cons, put, beq_self_eq_true, ite_true, content, tail] using
      (hq.map put).map content
  change (l.map content).Perm ((rest.map put ++ [ho]).map content)
  rw [List.map_append]
  apply (hp.map content).trans
  apply ((hq.map content).cons (content hn)).trans
  exact ((List.Perm.swap _ _ _).trans (mid.symm.cons (content ho))).trans (List.perm_append_comm (l₁ := [content ho]))

/-! Following a jump through the pending frames. -/

variable {j : JInfo} {label : Label} {k : List CoreE.Frame} {sk : List SFrame}

/-- Every visible plan comes from a join on the dynamic continuation. Crossing
a nested join adds its plans to the right of the target's list. -/
private theorem find_join {x : CoreE.Ctx} {js : List JInfo}
    (K : KontRel cx ke T W x k sk js vs) (hj : j ∈ js) :
    ∃ defs tail b live joins rest vf,
      findJoin j.label k = some (defs, tail) ∧ depth tail = j.lvl ∧
      j.modes.length = j.params.length ∧ (CoreE.Frame.join defs :: tail).Sublist k ∧
      js = joins ++ rest ∧ (∀ v ∈ vf, v ∈ vs) ∧
      KontRel cx ke T W x (.join defs :: tail) [.out b live] joins vf ∧
      ∃ c0 atK plans live0, JoinOk cx ke T W c0 defs b live0 atK plans ∧ live = live0.map .var ∧
        joins = c0.joins ++ plans.map (·.info) := by
  induction K with
  | nil => cases hj
  | @frame f sf kE sk js vf vk hf _ sub _ ih =>
    have skip : findJoin j.label (f :: kE) = findJoin j.label kE := by
      cases f <;> try rfl
      cases sf <;> contradiction
    obtain ⟨d, l, b, a, js', r, v, found, hd, hm, sl, e, sub', kr, J⟩ := ih hj
    exact ⟨d, l, b, a, js', r, v, skip.trans found, hd, hm, sl.cons _, e,
      fun u hu => sub u (sub' u hu), kr, J⟩
  | outCase _ _ _ _ _ ih => exact ih hj
  | @outJoin defs kE b live c atK plans vj vk ok kr sub ag dep sc nd fresh ih =>
    rcases List.mem_append.mp hj with outer | inner
    · have skip : defs.any (·.1 == j.label) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨d, hd, he⟩ := List.any_eq_true.mp h
        exact fresh j.label (List.mem_map.mpr ⟨d, hd, beq_iff_eq.mp he⟩) (List.mem_map_of_mem outer)
      obtain ⟨d, l, b', a, js', r, v, found, hd, hm, sl, e, sub', kr', J⟩ := ih outer
      refine ⟨d, l, b', a, js', r ++ plans.map Plan.info, v, ?_, hd, hm, sl.cons _, ?_,
        fun u hu => sub u (sub' u hu), kr', J⟩
      · simp [findJoin, skip, found]
      · rw [e, List.append_assoc]
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp inner
      have mem : p ∈ (defs.zip plans).map Prod.snd := by
        rw [List.map_snd_zip (Nat.le_of_eq ok.len)]
        exact hp
      obtain ⟨⟨d, p'⟩, hd, rfl⟩ := List.mem_map.mp mem
      obtain ⟨hl, hlvl, _, hmode, hparam, _⟩ := ok.plan _ hd
      have hit : defs.any (·.1 == p'.info.label) = true :=
        List.any_eq_true.mpr ⟨d, (List.of_mem_zip hd).1, beq_iff_eq.mpr hl.symm⟩
      refine ⟨defs, kE, b, live.map Atom.var, _, [], vj, ?_, dep.trans hlvl.symm, ?_, .refl _,
        (List.append_nil _).symm, fun _ h => h, .outJoin ok kr sub ag dep sc nd fresh, _, _, _, _, ok, rfl, rfl⟩
      · simp only [findJoin, hit, ite_true]
      · rw [hmode, hparam, List.length_map, List.length_map]

private theorem jump_keep (ok : JumpOk T c label as j) (len : j.modes.length = j.params.length)
    {z : VarId} (hz : heldVar c.held (.var z) = true) :
    z ∈ heldArgs j as ↔ Atom.var z ∈ as := by
  rw [heldArgs, List.mem_filterMap]
  constructor
  · rintro ⟨⟨m, a⟩, hm, he⟩
    have hma : heldVar c.held a = (m != .none) := ok.held _ hm
    have ha := (List.of_mem_zip hm).2
    cases a with
    | lit =>
      cases m <;> simp [heldVar] at hma he
    | var y =>
      cases m <;> simp [argVar] at he
      all_goals exact he ▸ ha
  · intro ha
    have mem : Atom.var z ∈ (j.modes.zip as).map Prod.snd := by
      rw [List.map_snd_zip (Nat.le_of_eq (ok.typed.1.trans len.symm))]
      exact ha
    obtain ⟨⟨m, a⟩, hm, e⟩ := List.mem_map.mp mem
    change a = Atom.var z at e
    subst a
    have hma : heldVar c.held (.var z) = (m != .none) := ok.held _ hm
    refine ⟨_, hm, ?_⟩
    cases m <;> simp [hz, argVar] at hma ⊢

private theorem kont_size {k' : List CoreE.Frame} (sub : k'.Sublist k) : kontSz k' ≤ kontSz k := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons _ _ ih => exact Nat.add_le_add_left ih _

private theorem jump_step (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = ks.status) (hstore : st.store = ks.store) (hstack : ks.stack = [fr])
    (hk : KontOk cx ke T W (Match.ctx σ st c fr) st.kont { c with ctl := .ret [] } vs)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as) (tags : ∀ ev ∈ evs, ev.Below st.tags)
    (ok : JumpOk T c label as j) (code : Direct cx ke T W (jumpCfg c j label as) fr)
    (step : tE cx.p cx.e h (st, tr) = (doJump st label evs, tr)) (pos : 0 < st.ctl.sz) :
    SimOne cx ke T W eid es h (st, tr) (ks, tr) := by
  obtain ⟨vf, sub, kr⟩ := hk
  obtain ⟨defs, tail, b, live, joins, rest, vj, found, hd, len, sl, eq, sub', target, J⟩ :=
    find_join kr (List.mem_of_find?_eq_some ok.find)
  rw [show j.label = label by simpa using List.find?_some ok.find] at found
  obtain ⟨hr, todo⟩ := leave_rel A hv j.lvl (keep := heldArgs j as) (fun a ha =>
    jump_keep ok len (LRel.any_tag A.held (List.any_eq_true.mpr ⟨a, ha, by simp⟩)))
  let st0 := { st with kont := .join defs :: tail }
  let c0 := { c with ctl := (jumpCfg c j label as).ctl, sk := [], lvl := j.lvl }
  have A0 : Agrees cx ke T W eid σ st0 c0 fr vs :=
    { A with
      depth := hd
      kontTags := fun f hf => A.kontTags f (sl.subset hf)
      kont := ⟨defs, tail, b, live, joins, rest, vj, rfl, findJoin_mem found, eq, fun v m => sub v (sub' v m), target, J⟩ }
  obtain ⟨A', val⟩ := move_holds A0 hr (leave_content _ _ _)
  left
  simp only [step, doJump, found, hd]
  refine ⟨⟨rfl, hs, hstore, fun _ => ⟨jumpCfg c j label as, fr, hstack, Or.inl ⟨σ, vs, ?_⟩⟩⟩, ?_⟩
  · exact { toAgrees := { A' with }
            code := Or.inl code
            ctl := ⟨todo, rfl, hv.imp fun v _ a _ => val v a⟩
            wellScoped := by intro _ e; cases e
            todo := fun _ _ h => by cases h; exact ⟨(leaveTo_todo A.unique _ _).1, (leaveTo_todo A.unique _ _).2, fun _ _ _ _ hn => by cases hn⟩
            ctlTags := tags }
  · have bound := kont_size sl
    change 0 + kontSz (.join defs :: tail) < st.ctl.sz + kontSz st.kont
    omega

/-! Inverting the return and its two continuations. -/

private def holdingStack : List SFrame → Prop
  | [] | .scope :: _ | .replace .. :: _ | .fail :: _ | .await _ :: _
  | .jump _ _ [] :: _ | .ret _ [] :: _ => True
  | _ => False

private theorem holding_stack {x : CoreE.Ctx} {js : List JInfo}
    (kr : KontRel cx ke T W x k sk js vs) (hn : ∀ b l r, sk ≠ .out b l :: r)
    (hp : ∀ f tail, k = f :: tail → holdingFrame f) : holdingStack sk := by
  cases kr with
  | nil => trivial
  | @frame f sf _ _ _ _ _ rel ok sub tl =>
    have hf := hp _ _ rfl
    cases f <;> simp only [holdingFrame] at hf <;> try contradiction
    case jump l d r =>
      cases r
      · cases sf <;> simp only [FrameRel] at rel <;> try contradiction
        rw [← rel.2.1]
        trivial
      · contradiction
    case ret d r =>
      cases r
      · cases sf <;> simp only [FrameRel] at rel <;> try contradiction
        rw [← rel.1]
        trivial
      · contradiction
    all_goals cases sf <;> first | contradiction | trivial
  | outCase | outJoin => exact absurd rfl (hn _ _ _)

private def popCfg (c : Cfg) (sf : SFrame) (sk : List SFrame) : Cfg :=
  { c with ctl := .ret [], sk, lvl := match sf with | .scope => c.lvl - 1 | _ => c.lvl }

private theorem pop_depth {x : CoreE.Ctx} {sf : SFrame} {f : CoreE.Frame}
    (rel : FrameRel x f sf) (dep : depth (f :: k) = c.lvl) :
    depth k = (popCfg c sf sk).lvl := by
  simp only [popCfg, ← dep]
  cases f <;> cases sf <;> first | rfl | contradiction

private theorem pop_frame (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .ret as)
    (hn : ∀ b l r, c.sk ≠ .out b l :: r) {sf : SFrame} (hsk : c.sk = sf :: sk) :
    ∃ f k, st.kont = f :: k ∧ FrameRel (Match.ctx σ st c fr) f sf ∧
      Agrees cx ke T W eid σ { st with kont := k } (popCfg c sf sk) fr vs := by
  have hk := A.kont
  simp only [KontOk, hc] at hk
  obtain ⟨vf, sub, kr⟩ := hk
  have dep := A.depth
  have tags := A.kontTags
  generalize st.kont = kont at kr dep tags
  generalize esk : c.sk = frames at kr
  generalize ej : c.joins = joins at kr
  cases kr with
  | nil => rw [esk] at hsk; contradiction
  | outCase | outJoin => exact absurd esk (hn _ _ _)
  | @frame f sf' k sk' _ _ vk rel _ sub' tail =>
    rw [esk] at hsk
    cases hsk
    rw [← ej] at tail
    exact ⟨f, k, rfl, rel, { A with
      depth := pop_depth rel dep
      kontTags := fun g hg => tags g (List.mem_cons_of_mem _ hg)
      kont := ⟨vk, fun v hv => sub v (sub' v hv), tail⟩ }⟩

private theorem ret_code {store : Store} (code : CodeAt cx ke T W store c fr) (hc : c.ctl = .ret as)
    (hp : holdingStack c.sk) :
    ∃ c', SStep cx ke T W c c' ∧ Direct cx ke T W c' fr := by
  obtain ⟨blk, hb, hi⟩ := codeAt_first code (by simp [hc])
  generalize he : blk.edge = ed at hi
  generalize hs : blk.stmts.toList.drop fr.pc = ss at hi
  cases hi with
  | silent step more => exact ⟨_, step, blk, hb, by rw [he, hs]; exact more⟩
  | case _ hsk | out _ hsk => rw [hsk] at hp; contradiction
  | _ => simp only [hc, reduceCtorEq] at *

private theorem one_value (M : Match cx ke T W eid σ st c fr vs) (he : st.ctl = .ret evs)
    {a : Atom} (hc : c.ctl = .ret [a]) :
    ∃ v, evs = [v] ∧ VAgree (Match.ctx σ st c fr) v a ∧ v.Below st.tags := by
  have hv := M.ctl
  rw [he, hc] at hv
  simp only [CtlRel] at hv
  cases hv with
  | cons r tail =>
    cases tail
    exact ⟨_, rfl, r, M.ctlTags _ (by rw [he]; exact List.mem_cons_self ..)⟩

private theorem tE_ret (hrun : st.status = .run) (he : st.ctl = .ret evs) :
    tE cx.p cx.e h (st, tr) = (retTo cx.p cx.e st evs, tr) := by
  rw [tE_quiet hrun (by simp [eventE, he]) (by simp [waitsE, he])]
  simp [stepE, hrun, he]

private theorem agree_forget {x : CoreE.Ctx} {gam : Array (Option Atom)} (h : Agree x gam vs)
    (ks : List VarId) : Agree x (forget gam ks) vs := by
  intro v hv a ha
  rw [forget, Array.getElem?_map] at ha
  obtain ⟨val, he, hv'⟩ := Option.map_eq_some_iff.mp ha
  apply h v hv a
  rw [he]
  cases val with
  | none => contradiction
  | some t =>
    cases t with
    | lit => exact congrArg some hv'
    | var z =>
      by_cases hz : z ∈ ks
      · simp [hz] at hv'
      · simpa [hz] using hv'

private theorem find_held {v : EV} {x : VarId} (hv : VAgree (Match.ctx σ st c fr) v (.var x))
    (hm : heldVar c.held (.var x) = true) :
    ∃ a ∈ st.held, v.tag = some a.tag ∧ σ a.tag = x ∧ st.held.find? (·.tag == a.tag) = some a := by
  obtain ⟨t, ht, e, hh⟩ := hv.2.2 x rfl hm
  have found : (st.held.find? (·.tag == t)).isSome := by rw [List.isSome_find?]; exact hh
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp found
  have he : a.tag = t := by simpa using List.find?_some ha
  rw [← he] at ht e ha
  exact ⟨a, List.mem_of_find?_eq_some ha, ht, e, ha⟩

private theorem append_value {x : CoreE.Ctx} {v : EV} {a : Atom}
    (r : LRel (VAgree x) evs as) (hva : VAgree x v a) :
    LRel (VAgree x) (evs ++ [v]) (as ++ [a]) := by
  induction r with
  | nil => exact .cons hva .nil
  | cons hv _ ih => exact .cons hv ih

private theorem append_tags {f : CoreE.Frame} {v : EV} (M : Match cx ke T W eid σ st c fr vs)
    (ek : st.kont = f :: k) (hv : v.Below st.tags) :
    ∀ ev ∈ f.evs ++ [v], ev.Below st.tags := by
  intro ev hm
  rcases List.mem_append.mp hm with old | last
  · exact M.kontTags f (by rw [ek]; exact List.mem_cons_self ..) ev old
  · rw [List.mem_singleton.mp last]
    exact hv

private theorem done_step {src : State} {rest : List (Nat × VarId)}
    (S : Setting cx ke T W eid es h) (A : Agrees cx ke T W eid σ st c fr vs)
    (hs : st.status = ks.status) (hstore : st.store = ks.store) (hstack : ks.stack = [fr])
    (hrun : ks.status = .run)
    (hk : KontOk cx ke T W (Match.ctx σ st c fr) st.kont { c with ctl := .ret [] } vs)
    (hv : LRel (VAgree (Match.ctx σ st c fr)) evs as) (tags : ∀ ev ∈ evs, ev.Below st.tags)
    (ok : ReturnOk cx c as rest)
    (code : Direct cx ke T W (checkedCfg cx c (.done as) (exitBy cx c .ok as rest)) fr)
    (step : tE cx.p cx.e h (src, tr) = (checked cx.p cx.e st (.done evs), tr))
    (hlt : kontSz st.kont < μE (src, tr)) :
    SimOne cx ke T W eid es h (src, tr) (ks, tr) :=
  checked_step (n := .done evs) (next := .done as) S A hs hstore hstack hrun hk hv tags
    ⟨rest, ok, rfl⟩ code step (by rw [afterSize, Nat.zero_add]; exact hlt)

private theorem pop_step (S : Setting cx ke T W eid es h) (M : Match cx ke T W eid σ st c fr vs)
    (hs : st.status = ks.status) (hstore : st.store = ks.store) (hstack : ks.stack = [fr])
    (hrun : st.status = .run) (he : st.ctl = .ret evs) (hn : ∀ b l r, c.sk ≠ .out b l :: r)
    (hp : ∀ f tail, st.kont = f :: tail → holdingFrame f) :
    SimOne cx ke T W eid es h (st, tr) (ks, tr) := by
  obtain ⟨as, hc⟩ : ∃ as, c.ctl = .ret as := by
    have r := M.ctl
    rw [he] at r
    cases e : c.ctl <;> rw [e] at r <;> simp [CtlRel] at r
    exact ⟨_, rfl⟩
  have hk := M.kont
  simp only [KontOk, hc] at hk
  have shape : holdingStack c.sk := by
    obtain ⟨_, _, kr⟩ := hk
    exact holding_stack kr hn hp
  have tags : ∀ ev ∈ evs, ev.Below st.tags := by simpa only [he, Ctl.evs] using M.ctlTags
  obtain ⟨_, step, code⟩ := ret_code M.code hc shape
  cases step with
  | top hc hsk ok =>
    have hv := M.ctl
    rw [he, hc] at hv
    have ek : st.kont = [] := by
      obtain ⟨vf, _, kr⟩ := hk
      rw [hsk] at kr
      generalize c.joins = js at kr
      generalize st.kont = k at kr ⊢
      cases kr
      rfl
    refine done_step (evs := evs) S M.toAgrees hs hstore hstack (hs.symm.trans hrun)
      hk hv tags ok code ?_ ?_
    · simp only [tE_ret hrun he, retTo, ek]
    · simp [μE, he, Ctl.sz]
  | @scopeRet as sk hc hsk =>
    obtain ⟨f, k, ek, rel, A⟩ := pop_frame M.toAgrees hc hn hsk
    cases f <;> try contradiction
    have hv := M.ctl
    rw [he, hc] at hv
    change LRel (VAgree (Match.ctx σ st c fr)) evs as at hv
    have hd : depth k = c.lvl - 1 := A.depth
    obtain ⟨hr, todo⟩ := leave_rel M.toAgrees hv (c.lvl - 1) (keep := atomVars as) (fun _ _ => mem_atomVars)
    obtain ⟨A', val⟩ := move_holds A hr (leave_content _ _ _)
    left
    simp only [tE_ret hrun he, retTo, ek, hd]
    refine ⟨⟨rfl, hs, hstore, fun _ => ⟨scopeCfg c as sk, fr, hstack, Or.inl ⟨σ, vs, ?_⟩⟩⟩, ?_⟩
    · exact { toAgrees := { A' with kont := A'.kont }
              code := Or.inl code
              ctl := ⟨todo, hv.imp fun v _ a _ => val v a⟩
              wellScoped := by intro _ e; cases e
              todo := fun _ _ h => by cases h; exact ⟨(leaveTo_todo M.unique _ _).1, (leaveTo_todo M.unique _ _).2, fun _ _ _ _ hn => by cases hn⟩
              ctlTags := tags }
    · simp only [μE, he, ek, kontSz, Ctl.sz, CoreE.Frame.sz, Next.w]
      omega
  | @awaitRet a l sk hc hsk =>
    obtain ⟨f, k, ek, rel, A⟩ := pop_frame M.toAgrees hc hn hsk
    cases f <;> try contradiction
    obtain ⟨v, rfl, hv, _⟩ := one_value M he hc
    refine checked_step (n := .park v) (next := .park a l) S A hs hstore hstack (hs.symm.trans hrun)
      A.kont hv tags rfl code ?_ ?_
    · simp only [tE_ret hrun he, retTo, ek]
    · simp only [μE, he, ek, kontSz, Ctl.sz, CoreE.Frame.sz, afterSize]
      omega
  | jumpDone hc hsk ok =>
    obtain ⟨f, k, ek, rel, _⟩ := pop_frame M.toAgrees hc hn hsk
    cases f <;> simp only [FrameRel] at rel <;> try contradiction
    obtain ⟨rfl, rfl, hd⟩ := rel
    obtain ⟨v, rfl, hv, htag⟩ := one_value M he hc
    refine jump_step M.toAgrees hs hstore hstack hk (append_value hd hv) (append_tags M ek htag) ok code ?_ ?_
    · simp only [tE_ret hrun he, retTo, ek]
    · simp [he, Ctl.sz]
  | retDone hc hsk ok =>
    obtain ⟨f, k, ek, rel, A⟩ := pop_frame M.toAgrees hc hn hsk
    cases f <;> simp only [FrameRel] at rel <;> try contradiction
    obtain ⟨rfl, hd⟩ := rel
    obtain ⟨v, rfl, hv, htag⟩ := one_value M he hc
    refine done_step S A hs hstore hstack (hs.symm.trans hrun) A.kont (append_value hd hv)
      (append_tags M ek htag) ok code ?_ ?_
    · simp only [tE_ret hrun he, retTo, ek]
    · simp only [μE, he, ek, Ctl.sz, kontSz]
      omega
  | @replaceRet r x xk sk hc hsk hr hne hx =>
    obtain ⟨f, k, ek, rel, A⟩ := pop_frame M.toAgrees hc hn hsk
    cases f <;> simp only [FrameRel] at rel <;> try contradiction
    obtain ⟨rfl, old, env, ho⟩ := rel
    change (st.env[_]?).join = some old at env
    obtain ⟨v, rfl, hv, _⟩ := one_value M he hc
    obtain ⟨a, ha, hta, ea, fa⟩ := find_held ho hx
    obtain ⟨b, hb, htb, eb, fb⟩ := find_held hv hr
    have diff : a.tag ≠ b.tag := fun e => hne (eb.symm.trans ((congrArg σ e.symm).trans ea))
    obtain ⟨held, _⟩ := p01 σ st.held c b.tag a.tag b a r xk M.held M.distinct fa fb ea eb diff
    obtain ⟨A', val⟩ := move_holds A held (replace_content M.unique hb ha diff)
    left
    simp only [tE_ret hrun he, retTo, ek, htb, env, Option.bind_some, hta, fa, fb]
    refine ⟨⟨rfl, hs, hstore, fun _ => ⟨replaceCfg c r xk sk, fr, hstack, Or.inl ⟨σ, vs, ?_⟩⟩⟩, ?_⟩
    · exact { toAgrees := { A' with agree := agree_forget A'.agree [xk], kont := A'.kont }
              code := Or.inl code
              ctl := ⟨by simp [Match.ctx, ea], LRel.cons (val _ _ hv) .nil⟩
              wellScoped := by intro _ e; cases e
              todo := fun _ _ h => by cases h; exact ⟨by simp, by simp⟩
              ctlTags := tags }
    · simp only [μE, he, ek, kontSz, Ctl.sz, CoreE.Frame.sz, Next.w]
      omega
  | @failRet a sk hc hsk =>
    obtain ⟨f, k, ek, rel, A⟩ := pop_frame M.toAgrees hc hn hsk
    cases f <;> try contradiction
    obtain ⟨v, rfl, hv, _⟩ := one_value M he hc
    have eval : evalAtoms fr.env [a] = some [v.v] := by
      simp [evalAtoms, show evalAtom fr.env a = some v.v from hv.1]
    obtain ⟨r, size⟩ := exit_rel (tr := tr) (k := .fault) (given := []) S A hs hstore eval rfl
      (.refl _) A.held A.ledger hstack code
    left
    simp only [tE_ret hrun he, retTo, ek, exitAll]
    refine ⟨r, ?_⟩
    rw [size]
    simp only [μE, he, ek, kontSz, Ctl.sz]
    omega
  | valuesNext _ k | valuesDone _ k | letRet _ k | seqRet _ k | opNext _ k | opDone _ k
  | jumpNext _ k | retNext _ k => rw [k] at shape; contradiction
  | _ => simp only [hc, reduceCtorEq] at *

private theorem zero_step (S : Setting cx ke T W eid es h) (M : Match cx ke T W eid σ st c fr vs)
    (hs : st.status = ks.status) (hstore : st.store = ks.store) (hstack : ks.stack = [fr])
    (hrun : st.status = .run) {e : Expr} (he : st.ctl = .eval e)
    (hz : e = .ret [] ∨ ∃ l, e = .jump l []) :
    SimOne cx ke T W eid es h (st, tr) (ks, tr) := by
  have hc : c.ctl = .eval e := by
    have r := M.ctl
    rw [he] at r
    cases eq : c.ctl <;> rw [eq] at r <;> simp [CtlRel] at r
    rw [r]
  have hk := M.kont
  simp only [KontOk, hc] at hk
  have step : tE cx.p cx.e h (st, tr) = (evalE cx.p cx.e st e, tr) := by
    rw [tE_quiet hrun (by simp [eventE, he]) (by simp [waitsE, he])]
    simp [stepE, hrun, he]
  obtain ⟨c', sil, code⟩ : ∃ c', SStep cx ke T W c c' ∧ Direct cx ke T W c' fr := by
    obtain ⟨blk, hb, hi⟩ := codeAt_eval M.code hc
    generalize hed : blk.edge = ed at hi
    generalize hss : blk.stmts.toList.drop fr.pc = ss at hi
    cases hi with
    | silent sil more => exact ⟨_, sil, blk, hb, by rw [hed, hss]; exact more⟩
    | _ => simp only [hc, reduceCtorEq] at *
  rcases hz with rfl | ⟨l, rfl⟩
  · cases sil with
    | ret0 _ ok =>
      exact done_step (evs := []) S M.toAgrees hs hstore hstack (hs.symm.trans hrun)
        hk .nil (by simp) ok code step (by simp [μE, he, Ctl.sz, Expr.sz, Expr.szs])
    | _ => simp only [hc, reduceCtorEq, SCtl.eval.injEq, Expr.ret.injEq] at *
  · cases sil with
    | jump0 eq ok =>
      rw [hc] at eq
      cases eq
      exact jump_step (evs := []) M.toAgrees hs hstore hstack hk .nil (by simp) ok code step
        (by simp [he, Ctl.sz, Expr.sz, Expr.szs])
    | _ => simp only [hc, reduceCtorEq, SCtl.eval.injEq, Expr.jump.injEq, and_false] at *

theorem p15 : HoldPopGoal := by
  constructor
  · rintro cx ke T W eid es h σ st tr c fr vs ⟨ks, tr'⟩ S M hstack htr hkr hstore hrun hn hp
    simp only at hstack htr hkr hstore
    subst tr'
    have hs := hrun.trans hkr.symm
    rcases hp with ⟨evs, f, k, he, ek, hf⟩ | ⟨evs, he, ek⟩
    · apply pop_step S M hs hstore.symm hstack hrun he hn
      intro g tail h
      rw [ek] at h
      cases h
      exact hf
    · exact pop_step S M hs hstore.symm hstack hrun he hn (by simp [ek])
  · rintro cx ke T W eid es h ⟨st, tr⟩ ⟨ks, tr'⟩ S ⟨htr, hs, hstore, hm⟩ hrun hp
    simp only at htr hs hstore hm hrun hp
    subst tr'
    obtain ⟨c, fr, hstack, hm⟩ := hm hrun
    rcases hm with ⟨σ, vs, M⟩ | E
    · rcases hp with he | ⟨l, he⟩
      · exact zero_step S M hs hstore hstack hrun he (Or.inl rfl)
      · exact zero_step S M hs hstore hstack hrun he (Or.inr ⟨l, rfl⟩)
    · obtain ⟨_, _, _, _, _, _, e, _⟩ := E.next
      rw [e] at hp
      simp at hp

end CoreE.Problems
