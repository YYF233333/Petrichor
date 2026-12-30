/-
Theorem 2, step 3: a value returns to a `case` frame. Core-K takes the arm of
the value's tag. A holding that the scrutinee had goes over to the parts of the
payload (`split_agrees`), and a value that is only lent lends them.
-/
module

public import CoreE.Proof.Split
import all CoreK.Prims
import all CoreK.Check
import all CoreK.Value
import all CoreK.Semantics
import all CoreE.Semantics
import all CoreE.Lower
import all CoreE.Trace

public section

namespace CoreE
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg} {fr : CoreK.Frame}
  {vs vf xs : List EVar} {arms : List (String × List EVar × Expr)} {k : List CoreE.Frame}
  {sk : List SFrame} {as : List Atom} {x : VarId} {v : EV} {body : Expr}
  {armsK : List Arm} {tag : String} {tags : List (String × List TyId)} {tys : List TyId}
  {ws : List Value} {ps zs : List VarId} {arm : Arm} {blk : Block} {t : TyId} {whole : Bool}

private theorem case_kont {X : CoreE.Ctx} {js : List JInfo}
    (kr : KontRel cx ke T W X (.case arms :: k) sk js vf)
    (hn : ∀ b l r, sk ≠ .out b l :: r) :
    ∃ sk' vk, sk = .case arms :: sk' ∧ scopeArms cx.e vf (js.map (·.label)) arms = .ok () ∧
      (∀ u ∈ vk, u ∈ vf) ∧ KontRel cx ke T W X k sk' js vk := by
  cases kr with
  | outCase => exact absurd rfl (hn _ _ _)
  | @frame _ sf _ _ _ _ _ rel ok sub tail =>
    cases sf <;> simp only [FrameRel] at rel
    exact ⟨_, _, by rw [rel], ok, sub, tail⟩

private theorem caseArms_whole {p : Program} {xt t : TyId} {tags : List (String × List TyId)}
    (h : caseArms p xt = some (t, true, tags)) :
    p.opened xt = (t, true) ∧ p.armsOf t = some tags := by
  unfold caseArms at h
  split at h
  · by_cases hc : (p.findTy .int != noRef && p.tyIdOf (.borrow (p.tyIdOf (.named "Task" #[]))) != noRef) = true <;>
      simp [hc] at h
  · cases ho : p.opened xt with
    | mk t' w =>
      rw [ho] at h
      cases ha : p.armsOf t' with
      | none => simp [ha] at h
      | some ts => simp [ha] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, ha⟩

private theorem impl_case {ss : List Stmt} {ed : Edge} (hi : Impl cx ke T W c ss ed)
    (hc : c.ctl = .ret as) (hsk : c.sk = .case arms :: sk) :
    ss = [] ∧ ∃ x t whole tags, ∃ (armsK : List Arm), as = [.var x] ∧ ed = .case (.var x) armsK.toArray ∧
      caseArms cx.sig (T x) = some (t, whole, tags) ∧
      (cx.sig.kindOf (T x) = .ctx → heldVar c.held (.var x) = false) ∧
      (whole = true → cx.sig.owns (T x) = true → heldVar c.held (.var x) = true) ∧ armsK.length = arms.length ∧
      ∀ aa ∈ armsK.zip arms, ∃ parts tys, tags.lookup aa.2.1 = some parts ∧
        tys = (if whole then parts else parts.map cx.sig.lentTy) ∧ aa.2.2.1.length = tys.length ∧
        ArmTo ke T W c.live aa.1 aa.2.1 tys (armCfg cx c x t whole aa.2.1 tys aa.2.2.1 aa.2.2.2 sk) := by
  cases hi with
  | silent hs _ => cases hs <;> simp_all
  | case he hk hca hnh has _ _ hl ha =>
    rw [hc] at he
    rw [hsk] at hk
    cases he
    cases hk
    exact ⟨rfl, _, _, _, _, _, rfl, rfl, hca, hnh, has, hl, ha⟩
  | _ => simp_all

/-- The two searches stop at the same position, including when neither finds a tag. -/
private theorem find_case (tag : String) (hl : armsK.length = arms.length)
    (ht : ∀ aa ∈ armsK.zip arms, aa.1.tag = aa.2.1) :
    Option.Rel (fun a b => (a, b) ∈ armsK.zip arms)
      (armsK.find? (·.tag == tag)) (arms.find? (·.1 == tag)) := by
  induction armsK generalizing arms with
  | nil => cases arms <;> simp at hl; exact .none
  | cons a as ih =>
    cases arms with
    | nil => simp at hl
    | cons b bs =>
      have e : a.tag = b.1 := ht (a, b) (List.mem_cons_self ..)
      simp only [List.find?_cons, e, List.zip_cons_cons]
      split
      · exact .some (List.mem_cons_self ..)
      · have r := ih (arms := bs) (by simpa using hl) (fun p hp => ht p (List.mem_cons_of_mem _ hp))
        generalize as.find? (·.tag == tag) = l, bs.find? (·.1 == tag) = r' at r ⊢
        cases r with
        | none => exact .none
        | some hm => exact .some (List.mem_cons_of_mem _ hm)

private theorem arm_scope {e : EEntry} {ls : List Label} (hs : scopeArms e vf ls arms = .ok ())
    (hm : (tag, xs, body) ∈ arms) :
    ∃ vs', bindNames e vf xs = .ok vs' ∧ scopeOk e vs' ls body = .ok () := by
  induction arms with
  | nil => contradiction
  | cons a arms ih =>
    simp only [scopeArms, Scope.scopeArms, CoreK.Except.bind_ok_iff] at hs
    obtain ⟨ns, hn, _, hb, ht⟩ := hs
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨ns, hn, hb⟩
    · exact ih ht hm

/-- The arm's body runs with its names bound to the payload. -/
private theorem arm_bindE (L : Lowered cx ke T W) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret as) (hk : st.kont = .case arms :: k) (hsk : c.sk = .case arms :: sk)
    (hm : (tag, xs, body) ∈ arms) (ks : List VarId) (runCtx : Option VarId) (loans : Loans) {evs : List EV}
    (args : LRel (VAgree (Match.ctx σ st c fr)) evs (ps.map .var)) (hl : xs.length = ps.length)
    (below : ∀ ev ∈ evs, ev.Below st.tags) (pc : fr.pc = 0)
    (hw : W fr.block = some { c with
      ctl := .eval body, sk := sk, gam := bindG (forget c.gam ks) xs (ps.map .var), runCtx, loans }) :
    ∃ vs', Match cx ke T W eid σ { st with ctl := .eval body, kont := k, env := EEnv.bind st.env xs evs }
      { c with ctl := .eval body, sk := sk, gam := bindG (forget c.gam ks) xs (ps.map .var), runCtx, loans } fr vs' := by
  have kr := A.kont
  simp only [KontOk, hc, hk, hsk] at kr
  obtain ⟨vf, sub, kr⟩ := kr
  obtain ⟨_, vk, heq, scope, sub', tail⟩ := case_kont kr (by simp)
  cases heq
  obtain ⟨vs', hb, hbody⟩ := arm_scope scope hm
  obtain ⟨rfl, names⟩ := bind_names hb
  have agree := agree_forget (vs := vf) (fun u hu => A.agree u (sub u hu)) ks
  have bound := agree_bind (x := Match.ctx σ st c fr) (env := st.env) agree args (by simpa using hl)
    fun u hu => by rw [A.envESize]; exact (names u hu).1
  have envTags := bind_tags (xs := xs) A.envTags below
  have keep := keeps_bindE (x := Match.ctx σ st c fr) (evs := evs) (V := c.live) (n := st.tags)
    (fun u hu => (names u hu).2) (fun u _ ev e t => A.envTags u.toNat ev t e)
  have dep := A.depth
  rw [hk] at dep
  have tags : ∀ f ∈ k, ∀ ev ∈ f.evs, ev.Below st.tags :=
    fun f hf => A.kontTags f (by rw [hk]; exact List.mem_cons_of_mem _ hf)
  obtain ⟨blk, hblk, hi⟩ := L.blocks _ _ hw
  refine ⟨vf ++ xs, { A with
    agree := bound
    envTags := envTags
    kontTags := tags
    envESize := (EEnv.size_bind ..).trans A.envESize
    depth := dep
    kont := ⟨vk, fun u hu => List.mem_append_left _ (sub' u hu), KontRel.keep keep tail ?_ sub' tags⟩
    code := .inl ⟨blk, hblk, by rw [pc]; exact hi⟩
    ctl := rfl
    todo := fun _ _ e => by cases e
    wellScoped := by intro e he; cases he; exact hbody
    ctlTags := by simp [Ctl.evs] }⟩
  intro z hz
  apply mem_live_sk
  rw [hsk, List.flatMap_cons]
  exact List.mem_append_right _ hz

/-- A scrutinee without a holding leaves the holdings as they are. -/
private theorem unheld (hv : VAgree (Match.ctx σ st c fr) v (.var x))
    (ht : heldTag st.held v = none) (own : List VarId) : refineS c.held x own = c.held := by
  have hne (a : Nat × VarId) (ha : a ∈ c.held) : a.2 ≠ x := by
    intro e
    obtain ⟨t, htag, _, hm⟩ := hv.2.2 x rfl (List.any_eq_true.mpr ⟨a, ha, beq_iff_eq.mpr e⟩)
    have h : heldTag st.held v = some t := Option.filter_eq_some_iff.mpr ⟨htag, hm⟩
    rw [ht] at h
    contradiction
  unfold refineS
  generalize c.held = l at hne ⊢
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih fun b hb => hne b (List.mem_cons_of_mem _ hb)]
    simp [hne a (List.mem_cons_self ..)]

/-- A payload that is only lent brings no holding. -/
private theorem lent_payload (he : evalAtoms fr.env (ps.map .var) = some ws) (fresh : ∀ y ∈ ps, y ∉ c.live) :
    LRel (VAgree (Match.ctx σ st c fr)) (ws.map ({ v := · })) (ps.map .var) := by
  obtain ⟨hl, hg⟩ := evalAtoms_spec he
  refine rel_of_getElem (by simpa using hl) fun i h1 h2 => ?_
  have h3 : i < ps.length := by simpa using h2
  have := hg i h2 (by simpa using h1)
  simp only [List.getElem_map] at this ⊢
  exact .plain this (fresh _ (List.getElem_mem h3))

/-- What the arm for the value's tag starts with. -/
private theorem arm_ret (L : Lowered cx ke T W) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret [.var x]) (hv : VAgree (Match.ctx σ st c fr) v (.var x))
    (hk : st.kont = .case arms :: k) (hsk : c.sk = .case arms :: sk)
    (he : caseTag v.v = some (tag, ws)) (hf : arms.find? (·.1 == tag) = some (tag, xs, body))
    (hca : caseArms cx.sig (T x) = some (t, whole, tags))
    (hnh : cx.sig.kindOf (T x) = .ctx → heldVar c.held (.var x) = false) {parts : List TyId}
    (hlook : tags.lookup tag = some parts) (htys : tys = if whole then parts else parts.map cx.sig.lentTy)
    (hl : xs.length = tys.length) (hp : ps.length = tys.length) (hty : ∀ yt ∈ ps.zip tys, T yt.1 = yt.2)
    (fresh : ∀ y ∈ ps, y ∉ c.live) (nd : ps.Nodup) (read : evalAtoms fr.env (ps.map .var) = some ws)
    {q : Program} (facts : PartFacts q) (howns : q.owns = cx.sig.owns) (typed : q.hasTys ws tys = true)
    (plain : whole = true → ∀ u ∈ tys, q.lent u = false)
    (tokens : whole = true → v.v.tokens = v.v.shell ++ ws.flatMap Value.tokens)
    {remaining : List Value}
    (erase : (if whole && heldVar c.held (.var x) then eraseAll fr.held v.v.shell else some fr.held) = some remaining)
    (pc : fr.pc = 0) (hw : W fr.block = some (armCfg cx c x t whole tag tys xs body sk ps)) :
    let st' := retTo cx.p cx.e st [v]
    st'.status = st.status ∧ st'.store = st.store ∧
      ∃ σ' vs', Match cx ke T W eid σ' st' (armCfg cx c x t whole tag tys xs body sk ps) { fr with held := remaining } vs' := by
  have hm := List.mem_of_find?_eq_some hf
  have hxs : xs.length = ps.length := hl.trans hp.symm
  have lend := lent_payload (σ := σ) (st := st) read fresh
  have untagged : ∀ ev ∈ ws.map (fun v => ({ v } : EV)), ev.Below st.tags := by
    intro ev hev t ht
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hev
    cases ht
  have arity : xs.length = ws.length := by
    have := (evalAtoms_spec read).1
    rw [List.length_map] at this
    exact hxs.trans this.symm
  -- The holdings stay as they are.
  have stays (same : (if whole then refineS c.held x (cx.sig.ownArgs ps tys) else c.held) = c.held)
      (hr : retTo cx.p cx.e st [v] = { st with
        ctl := .eval body, kont := k, env := EEnv.bind st.env xs (ws.map fun v => ({ v } : EV)) }) :
      let st' := retTo cx.p cx.e st [v]
      st'.status = st.status ∧ st'.store = st.store ∧
        ∃ σ' vs', Match cx ke T W eid σ' st' (armCfg cx c x t whole tag tys xs body sk ps) fr vs' := by
    unfold armCfg at hw ⊢
    rw [same] at hw ⊢
    rw [hr]
    obtain ⟨vs', m⟩ := arm_bindE L A hc hk hsk hm _ _ _ lend hxs untagged pc hw
    exact ⟨rfl, rfl, σ, vs', m⟩
  cases ht : heldTag st.held v with
  | none =>
    simp only [(heldTag_atom A.held hv).2 ht, Bool.and_false, Bool.false_eq_true, ite_false, Option.some.injEq] at erase
    subst remaining
    refine stays (by split <;> first | exact unheld hv ht _ | rfl) ?_
    simp [retTo, hk, he, hf, ht, arity]
  | some u =>
    obtain ⟨htag, a, hain, rfl⟩ := heldTag_some ht
    have hx : σ a.tag = x := (Atom.var.inj (hv.2.1 _ htag (List.any_eq_true.mpr ⟨a, hain, by simp⟩))).symm
    have found : st.held.find? (·.tag == a.tag) = some a := find_tag A.unique hain
    cases whole with
    | false =>
      simp at erase; subst remaining
      have aty : ∃ t', cx.p.sigma.opened a.ty = (t', false) := by
        have htx : a.ty = T x := by rw [← (A.vals a hain).2, hx]
        rw [htx]
        unfold caseArms at hca
        split at hca
        · rename_i hkctx
          have hheld := ((heldTag_atom A.held hv).1 _ ht).2
          rw [hnh (beq_iff_eq.mp hkctx)] at hheld
          cases hheld
        · cases ho : cx.sig.opened (T x) with
          | mk t' w =>
            rw [ho] at hca
            cases ha' : cx.sig.armsOf t' with
            | none => simp [ha'] at hca
            | some ts => simp [ha'] at hca; rcases hca with ⟨rfl, rfl, rfl⟩; exact ⟨t', ho⟩
      obtain ⟨t', aty⟩ := aty
      refine stays rfl ?_
      simp [retTo, hk, he, hf, ht, found, aty, arity]
    | true =>
      obtain ⟨ho, ha⟩ := caseArms_whole hca
      have aty : cx.p.sigma.opened a.ty = (t, true) := by rw [← (A.vals a hain).2, hx]; exact ho
      simp only [ite_true] at htys
      subst htys
      simp only [((heldTag_atom A.held hv).1 _ ht).2, Bool.and_self, ite_true] at erase
      obtain ⟨σ', A', rel, below⟩ := split_agrees A hc hv hain htag read hp nd fresh hty facts howns typed (plain rfl) (tokens rfl) erase
      have armsE : cx.p.sigma.armsOf t = some tags := ha
      have hr : retTo cx.p cx.e st [v] = { (splitHolding cx.p st a ws tys).1 with
          ctl := .eval body, kont := k, env := EEnv.bind st.env xs (splitHolding cx.p st a ws tys).2 } := by
        simp [retTo, hk, he, hf, ht, found, aty, armsE, hlook, arity]
        rfl
      unfold armCfg at hw ⊢
      simp only [ite_true] at hw ⊢
      rw [hr]
      obtain ⟨vs', m⟩ := arm_bindE L A' hc hk hsk hm _ _ _ rel hxs below pc hw
      exact ⟨rfl, rfl, σ', vs', m⟩

/-- A value returns to a `case` frame. -/
theorem step_case_pop :
    PopGoal fun _ st => ∃ v arms k, st.ctl = .ret [v] ∧ st.kont = .case arms :: k := by
  rintro cx ke T W eid es h σ st tr c fr vs ⟨s, tr'⟩ S F M hs htr hr hstore hrun hn ⟨v, arms, k, hret, hk⟩
  simp only at hs htr hr hstore
  subst tr'
  refine Or.inr ⟨0, ?_, ?_⟩
  rotate_left
  · intro i hi
    have : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    exact ⟨Or.inl rfl, fun _ => by simpa [iter] using congrArg List.length hs⟩
  have ctl := M.ctl
  rw [hret] at ctl
  obtain ⟨as, hc, vals⟩ : ∃ as, c.ctl = .ret as ∧ LRel (VAgree (Match.ctx σ st c fr)) [v] as := by
    cases e : c.ctl <;> rw [e] at ctl <;> simp [CtlRel] at ctl
    exact ⟨_, rfl, ctl⟩
  have kr := M.kont
  simp only [KontOk, hc, hk] at kr
  obtain ⟨vf, _, kr⟩ := kr
  obtain ⟨sk, _, hsk, _⟩ := case_kont kr hn
  obtain ⟨blk, hb, hi⟩ := codeAt_first M.code (by simp [hc])
  obtain ⟨hend, x, t, whole, tags, armsK, rfl, hedge, hca, hnh, has, hl, ha⟩ := impl_case hi hc hsk
  have hv : VAgree (Match.ctx σ st c fr) v (.var x) := by cases vals; assumption
  have ev : evalAtom fr.env (.var x) = some v.v := hv.1
  have hblk : fr.blk (kprog cx es) = blk := by simp [CoreK.Frame.blk, Program.entry, M.entry, S.entry, hb]
  have hpc : ¬ fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp hend
  have hs' : (s, tr) = ((⟨[fr], s.store, .run⟩ : CoreK.State), tr) := by rw [← hs, ← hr]
  -- Theorem 1: the value has a tag, and an arm takes its payload.
  obtain ⟨v', tag, ws, arm, hv', hct, hfind, harity, htok⟩ := (hs' ▸ F).case hblk hpc hedge
  obtain rfl : v.v = v' := Option.some.inj (ev.symm.trans hv')
  have rel := find_case tag hl (fun aa hm => by
    obtain ⟨_, _, _, _, _, _, _, e, _⟩ := ha aa hm
    exact e)
  have hK : armsK.find? (·.tag == tag) = some arm := by simpa [findArm] using hfind
  rw [hK] at rel
  generalize hE : arms.find? (·.1 == tag) = b at rel
  cases rel with
  | @some _ b pair =>
  obtain ⟨tag', xs, body⟩ := b
  obtain rfl : tag' = tag := by simpa using List.find?_some hE
  obtain ⟨parts, tys, hlook, htys, hxs, zs, ps, _, hz, args, zl, pl, ty, zf, pf, zn, pn, hp, hw⟩ := ha _ pair
  have binds : arm.binds ∈ blk.edge.armBinds.toList := by
    rw [hedge, Edge.armBinds, Array.toList_map, List.toList_toArray]
    exact List.mem_map_of_mem (List.mem_of_find?_eq_some hK)
  have target : arm.target ∈ blk.edge.targets.toList := by
    rw [hedge, Edge.targets, Array.toList_map, List.toList_toArray]
    exact List.mem_map_of_mem (List.mem_of_find?_eq_some hK)
  have zlen : zs.length = ws.length := by rw [← hz, Array.length_toList]; exact harity.symm
  have fair0 : Fair (kprog cx es) h (⟨[fr], s.store, .run⟩, tr) := hs' ▸ F
  obtain ⟨tx, fit⟩ := fair0.scrutinee hblk hpc hedge (by simp [Program.entry, M.entry, S.entry]) S.lowered.types hv'
  have charge : caseHeld (kprog cx es) fr (.var x) v.v =
      (if whole && heldVar c.held (.var x) then eraseAll fr.held v.v.shell else some fr.held) := by
    simp only [caseHeld, tx]
    have ho : (kprog cx es).opened (T x) = cx.sig.opened (T x) := by
      simp only [Program.opened, kindOf_entries, lent_entries]
    rw [ho]
    by_cases ctx : cx.sig.kindOf (T x) = .ctx
    · obtain ⟨k, i, hv⟩ := Value.ofKind_ctx (ofKind_of_fits (by rw [kindOf_entries]; exact ctx) rfl fit)
      simp [hv, Value.shell, eraseAll, hnh ctx]
    have open_ : cx.sig.opened (T x) = (t, whole) := by
      unfold caseArms at hca
      rw [ite_eq_right (by simpa using ctx)] at hca
      cases e : cx.sig.opened (T x) with
      | mk a b =>
        rw [e] at hca
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hca
        obtain ⟨_, _, rfl, rfl, _⟩ := hca
        rfl
    rw [open_]
    cases whole with
    | false => simp
    | true =>
      cases owns : cx.sig.owns (T x) with
      | true => simp [has rfl owns]
      | false =>
        have lent := ((opened_ok (p := kprog cx es) (ho.trans open_) fit).2 rfl).2
        have zero := tokens_of_free (sigma_facts (check_sigma F.checked)).parts fit lent ((owns_entries es _).trans owns)
        have sh : v.v.shell = [] := by cases e : v.v <;> first | rfl | simp [e, Value.tokens] at zero
        simp [sh, eraseAll]
  obtain ⟨remaining, er⟩ : ∃ r, caseHeld (kprog cx es) fr (.var x) v.v = some r := by
    cases er : caseHeld (kprog cx es) fr (.var x) v.v with
    | some r => exact ⟨r, rfl⟩
    | none =>
      have bad := fair0.step.not_stuck .unheld
      rw [tK_run rfl] at bad
      simp [step, hblk, hpc, execEdge, hedge, ev, hct, hfind, er, CoreK.State.stuck] at bad
  obtain ⟨f, take, block, pc, Af, keep, read⟩ := arm_lands S M.toAgrees (by simp [hc]) hb binds target hz args hp zf pf
    zn pn zlen (by rw [pl, ← zl, zlen]) remaining []
  rw [List.append_nil] at take
  have Af : Agrees cx ke T W eid σ st c { f with held := fr.held } vs :=
    { Af with ledger := M.ledger }
  have hvf : VAgree (Match.ctx σ st c f) v (.var x) := by
    have below := M.ctlTags
    rw [hret] at below
    have := LRel.keep keep (.cons hv .nil) (fun z hz => by
      rw [Cfg.live, List.mem_eraseDups, hc]; exact List.mem_append_right _ hz) below
    cases this; assumption
  have moved : tK (kprog cx es) h (s, tr) = ((⟨[{ f with held := remaining }], s.store, .run⟩ : CoreK.State), tr) := by
    rw [hs', tK_quiet rfl (by simp [eventK, hblk, hpc, hedge]) (by simp [waitsK, hblk, hpc, hedge])]
    simp [step, hblk, hpc, execEdge, hedge, ev, hct, hfind, er, take]
  -- The block's parameters have the types of the parts.
  have fair := (moved ▸ F.step : Fair (kprog cx es) h _)
  obtain ⟨dest, hd, hps⟩ := hp
  have typed := fair.params (T := T) (ps := ps) (tb := dest)
    (by rw [show f.entry = eid from Af.entry, block]; simp [Program.entry, S.entry, hd]) hps read
  have tysT : ps.map T = tys := by
    refine List.ext_getElem (by simpa using pl) fun i h1 h2 => ?_
    have h3 : i < ps.length := by simpa using h1
    rw [List.getElem_map]
    have := ty (ps[i], tys[i]) (by
      rw [← List.getElem_zip (h := by rw [List.length_zip]; omega)]; exact List.getElem_mem _)
    exact this
  rw [tysT] at typed
  have facts := (sigma_facts (check_sigma F.checked)).parts
  have plain : whole = true → ∀ u ∈ tys, (kprog cx es).lent u = false := by
    rintro rfl u hu
    obtain ⟨ho, ht⟩ := caseArms_whole hca
    obtain ⟨rfl, hlent⟩ : t = T x ∧ cx.sig.lent (T x) = false := by
      unfold Program.opened at ho
      split at ho <;> simp only [Prod.mk.injEq, Bool.false_eq_true, and_false] at ho
      exact ⟨ho.1.symm, by simpa using ho.2⟩
    simp only [ite_true] at htys
    subst htys
    exact facts.plain (by rw [kindOf_entries]; exact armsOf_parts ht hlook u hu) (by rw [lent_entries]; exact hlent)
  have tokens : whole = true → v.v.tokens = v.v.shell ++ ws.flatMap Value.tokens := by
    intro hwh
    refine htok.resolve_right fun ⟨⟨i, e⟩, lends⟩ => ?_
    -- A context lends the running task, and no part of a value is a borrow.
    rw [e] at hct
    cases hct
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp zlen
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (show ps.length = 1 by rw [pl, ← zl]; rfl)
    obtain ⟨a, hk⟩ := lends z dest y (T y) (by rw [← Array.toList_inj, hz]) (by rw [← Array.toList_inj, args]; rfl)
      (by simp [Program.entry, M.entry, S.entry, hd]) (by rw [← Array.toList_inj, hps]; rfl)
    have := plain hwh (T y) (by rw [← tysT]; exact List.mem_cons_self ..)
    simp [Program.lent, Program.borrowish, hk] at this
  rw [← block] at hw
  obtain ⟨status, store, σ', vs', m⟩ := arm_ret S.lowered Af hc hvf hk hsk hct hE hca hnh hlook htys hxs pl ty pf pn read
    facts (funext (owns_entries es)) typed plain tokens (charge.symm.trans er) pc hw
  change SimRel cx ke T W eid (tE cx.p cx.e h (st, tr)) (tK (kprog cx es) h (s, tr))
  rw [tE_quiet hrun (by simp [eventE, hret]) (by simp [waitsE, hret]), moved]
  simp only [stepE, hrun, hret]
  exact ⟨rfl, status.trans hrun, store.trans hstore.symm, fun _ => ⟨_, _, rfl, Or.inl ⟨σ', vs', m⟩⟩⟩

end CoreE
