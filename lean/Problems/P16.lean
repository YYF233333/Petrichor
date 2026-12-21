import Problems.P02

namespace CoreE.Problems
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {es : Array Entry} {h : THost} {σ : Nat → VarId} {st : State} {c : Cfg} {fr : CoreK.Frame}
  {vs vf xs : List EVar} {arms : List (String × List EVar × Expr)} {k : List CoreE.Frame}
  {sk : List SFrame} {as : List Atom} {x : VarId} {v : EV} {body : Expr}
  {armsK : List Arm} {tag : String} {tags : List (String × List TyId)} {tys : List TyId}
  {ws : List Value} {ps zs : List VarId} {arm : Arm} {blk : Block}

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

private theorem impl_case {ss : List Stmt} {ed : Edge} (hi : Impl cx ke T W c ss ed)
    (hc : c.ctl = .ret as) (hsk : c.sk = .case arms :: sk) :
    ss = [] ∧ ∃ x tags, ∃ (armsK : List Arm), as = [.var x] ∧ ed = .case (.var x) armsK.toArray ∧
      caseTags cx.sig (T x) = some tags ∧ armsK.length = arms.length ∧
      ∀ aa ∈ armsK.zip arms, ∃ tys, tags.lookup aa.2.1 = some tys ∧ aa.2.2.1.length = tys.length ∧
        ArmTo ke T W c.live aa.1 aa.2.1 tys (armCfg c x aa.2.2.1 aa.2.2.2 sk) := by
  cases hi with
  | silent hs _ => cases hs <;> simp_all
  | case he hk ht _ _ hl ha =>
    rw [hc] at he
    rw [hsk] at hk
    cases he
    cases hk
    exact ⟨rfl, _, _, _, rfl, rfl, ht, hl, ha⟩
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
    simp only [scopeArms, CoreK.Except.bind_ok_iff] at hs
    obtain ⟨ns, hn, _, hb, ht⟩ := hs
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨ns, hn, hb⟩
    · exact ih ht hm

private theorem payload {p : Program} {t : TyId} {val : Value}
    (ht : caseTags p t = some tags) (hl : tags.lookup tag = some tys)
    (he : caseTag val = some (tag, ws)) :
    (ws = [] ∧ tys = [] ∧ val.tokens = []) ∨ ∃ w, ws = [w] ∧ tys = [relClass p t] ∧ val.tokens = w.tokens := by
  unfold caseTags at ht
  split at ht <;> cases ht
  all_goals
    cases val
    case bool b => cases b <;> cases he <;> cases hl <;> exact .inl ⟨rfl, rfl, rfl⟩
    case ctx k _ => cases k <;> cases he <;> cases hl
    all_goals cases he <;> cases hl
    all_goals first | exact .inl ⟨rfl, rfl, rfl⟩ | exact .inr ⟨_, rfl, by simp_all [relClass], rfl⟩

/-- The arm first binds its payload and then passes it to the block parameters.
Neither write changes a live variable or the entry's context. -/
private theorem arm_bindK (S : Setting cx ke T W eid es h) (M : Match cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret [.var x]) (hv : VAgree (Match.ctx σ st c fr) v (.var x))
    (hb : ke.blocks[fr.block]? = some blk) (he : blk.edge = .case (.var x) armsK.toArray)
    (hm : arm ∈ armsK) (hz : arm.binds.toList = zs) (ha : arm.target.args.toList = zs.map .var)
    (hzf : ∀ z ∈ zs, z ∉ c.live) (hpf : ∀ p ∈ ps, p ∉ c.live)
    (hp : Params ke T arm.target.block.toNat ps)
    (hl : zs.length = ws.length) (hw : ws = [] ∨ ∃ w, ws = [w]) :
    ∃ fr', takeArm (kprog cx es) fr arm ws [] = .ok fr' ∧
      fr'.block = arm.target.block.toNat ∧ fr'.pc = 0 ∧
      Agrees cx ke T W eid σ st c fr' vs ∧ VAgree (Match.ctx σ st c fr') v (.var x) ∧
      ∀ y w, ps = [y] → ws = [w] → evalAtom fr'.env (.var y) = some w := by
  obtain ⟨dest, hd, hps⟩ := hp
  have binds : arm.binds ∈ blk.edge.armBinds.toList := by
    rw [he, Edge.armBinds, Array.toList_map, List.toList_toArray]
    exact List.mem_map_of_mem hm
  have target : arm.target ∈ blk.edge.targets.toList := by
    rw [he, Edge.targets, Array.toList_map, List.toList_toArray]
    exact List.mem_map_of_mem hm
  have param (y : VarId) (hy : y ∈ ps) : (y, T y) ∈ dest.params.toList := by
    rw [hps]; exact List.mem_map_of_mem (f := fun z => (z, T z)) hy
  let env := fr.env.bind zs ws
  let fr' := { fr with block := arm.target.block.toNat, pc := 0, env := env.bind ps ws }
  have eval : evalAtoms env (zs.map .var) = some ws := by
    rcases hw with rfl | ⟨w, rfl⟩
    · simp [List.length_eq_zero_iff.mp hl, evalAtoms]
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp hl
    have bound : z.toNat < fr.env.size := by
      rw [M.envSize]
      exact (S.lowered.binds _ _ hb).2.2 _ binds z (by simp [hz])
    simp [env, evalAtoms, evalAtom, Env.bind_one, Env.get_set_eq bound]
  have below : ∀ u ∈ vs, ∀ ev, (st.env[u.toNat]?).join = some ev → ev.Below st.tags :=
    fun u _ ev e t => M.envTags u.toNat ev t e
  have keep : Keeps (Match.ctx σ st c fr) (Match.ctx σ st c fr') c.live st.tags vs :=
    (keeps_bindK (ws := ws) hzf below).trans (keeps_bindK (ws := ws) hpf below)
  have read (y : VarId) (hy : y ∈ c.live) : fr'.env.get y = fr.env.get y :=
    (Env.get_bind_not_mem (fun hm => hpf y hm hy)).trans (Env.get_bind_not_mem (fun hm => hzf y hm hy))
  refine ⟨fr', ?_, rfl, rfl, ?_, ⟨?_, hv.2⟩, ?_⟩
  · have entry : (kprog cx es).entry fr.entry = ke := by simp [Program.entry, M.entry, S.entry]
    simp [takeArm, goto, entry, hd, hz, ha, hps, Function.comp_def, fr', env, show
      evalAtoms (fr.env.bind zs ws) (zs.map .var) = some ws from eval]
  · refine { M.toAgrees with
      agree := Agree.keep keep M.agree (fun _ h => h) (fun _ _ _ hz => mem_live_gam hz)
      vals := ?_
      envSize := by simp [fr', env, M.envSize]
      kont := ?_
      runCtx := ?_ }
    · intro a ha
      have hy : σ a.tag ∈ c.live := by
        apply mem_live_held
        rw [← M.held.vars]
        exact List.mem_map_of_mem (List.mem_map_of_mem ha)
      exact ⟨(read _ hy).trans (M.vals a ha).1, (M.vals a ha).2⟩
    · have kr := M.kont
      simp only [KontOk, hc] at kr ⊢
      obtain ⟨vf, sub, tail⟩ := kr
      exact ⟨vf, sub, KontRel.keep keep tail (fun _ h => mem_live_sk h) sub M.kontTags⟩
    · intro cv hcv
      obtain ⟨⟨b, hb0, hin⟩, k, n, hs, hv, hk⟩ := M.runCtx cv hcv
      have inp := S.lowered.inputs _ _ _ hb hb0
      have hne : arm.target.block.toNat ≠ 0 :=
        fun e => inp.1 _ target (UInt32.toNat_inj.mp e)
      have vz : cv ∉ zs := fun h => inp.2.2.2 _ binds cv (hz.symm ▸ h) hin
      have vp : cv ∉ ps := fun h => (S.lowered.inputs _ _ _ hd hb0).2.1 hne _ (param cv h) hin
      exact ⟨⟨b, hb0, hin⟩, k, n, hs, (Env.get_bind_not_mem vp).trans ((Env.get_bind_not_mem vz).trans hv), hk⟩
  · refine (read _ ?_).trans hv.1
    unfold Cfg.live
    rw [List.mem_eraseDups, hc]
    exact List.mem_append_right _ (mem_atomVars.mpr (List.mem_cons_self ..))
  · rintro y w rfl rfl
    have bound : y.toNat < env.size := by
      simp only [env, Env.size_bind, M.envSize]
      exact (S.lowered.binds _ _ hd).1 _ (param y (List.mem_cons_self ..))
    exact Env.get_set_eq bound

private theorem change_held (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .ret as)
    {σ' : Nat → VarId} {he : List HoldE} {hs : List (Nat × VarId)} {n : Nat}
    (hr : LRel (HoldRel σ') he hs) (hd : Distinct σ' he) (hu : (he.map HoldE.tag).Nodup)
    (hv : ∀ a ∈ he, evalAtom fr.env (.var (σ' a.tag)) = some a.val ∧ T (σ' a.tag) = a.ty)
    (hp : fr.held.Perm (he.flatMap (·.val.tokens))) (ht : ∀ a ∈ he, a.tag < n) (hn : st.tags ≤ n)
    (keep : Keeps (Match.ctx σ st c fr) ⟨σ', he, hs, st.env, fr.env⟩ c.live st.tags vs) :
    Agrees cx ke T W eid σ' { st with held := he, tags := n } { c with held := hs } fr vs := by
  refine { A with
    agree := Agree.keep keep A.agree (fun _ h => h) (fun _ _ _ hg => mem_live_gam hg)
    held := hr
    distinct := hd
    unique := hu
    vals := hv
    ledger := hp
    tags := ht
    envTags := fun i ev t e et => Nat.lt_of_lt_of_le (A.envTags i ev t e et) hn
    kontTags := fun f hf ev he t et => Nat.lt_of_lt_of_le (A.kontTags f hf ev he t et) hn
    kont := ?_ }
  have k := A.kont
  simp only [KontOk, hc] at k ⊢
  obtain ⟨vf, sub, tail⟩ := k
  exact ⟨vf, sub, KontRel.keep keep tail (fun _ h => mem_live_sk h) sub A.kontTags⟩

private theorem drop_held (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .ret [.var x])
    (hv : VAgree (Match.ctx σ st c fr) v (.var x)) {t : Nat}
    (ht : heldTag st.held v = some t) (hempty : v.v.tokens = []) :
    Agrees cx ke T W eid σ { st with held := st.held.filter (·.tag != t) }
      { c with held := refineS c.held x [] } fr vs := by
  obtain ⟨htag, hm⟩ := Option.filter_eq_some_iff.mp ht
  have hx : x = σ t := Atom.var.inj (hv.2.1 t htag hm)
  subst x
  have sub := List.filter_sublist (p := fun a : HoldE => a.tag != t) (l := st.held)
  refine change_held A hc (takeTag_rel A.held A.distinct hm)
    (fun a ha b hb => A.distinct a (sub.subset ha) b (sub.subset hb))
    (A.unique.sublist (sub.map _)) (fun a ha => A.vals a (sub.subset ha))
    (A.ledger.trans ?_) (fun a ha => A.tags a (sub.subset ha)) (Nat.le_refl _)
    (keeps_drop (fun u _ ev e t => A.envTags u.toNat ev t e))
  have empty (a : HoldE) (ha : a ∈ st.held) (e : a.tag = t) : a.val.tokens = [] := by
    have h := (A.vals a ha).1
    rw [e] at h
    rw [Option.some.inj (h.symm.trans hv.1), hempty]
  apply List.Perm.of_eq
  generalize st.held = l at empty ⊢
  induction l with
  | nil => rfl
  | cons a l ih =>
    have tail := ih (fun b hb => empty b (List.mem_cons_of_mem _ hb))
    by_cases e : a.tag = t
    · simp [e, empty a (List.mem_cons_self ..) e, tail]
    · simp [e, tail]

/-- Moving a held Full to its payload leaves the tokens in place. A value in
a pending frame cannot carry the new tag or refer to the fresh parameter. -/
private theorem full_held (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .ret [.var x])
    (hv : VAgree (Match.ctx σ st c fr) v (.var x)) {t : Nat} {y : VarId} {w : Value}
    (ht : heldTag st.held v = some t) (htok : v.v.tokens = w.tokens)
    (hy : y ∉ c.live) (hty : T y = relClass cx.sig (T x)) (hw : evalAtom fr.env (.var y) = some w) :
    let σ' := renameAt σ st.tags y
    let st' := { st with held := rerecord st.held t st.tags w (relClass cx.sig), tags := st.tags + 1 }
    let c' := { c with held := refineS c.held x [y] }
    Agrees cx ke T W eid σ' st' c' fr vs ∧
      VAgree (Match.ctx σ' st' c' fr) ⟨w, some st.tags⟩ (.var y) := by
  intro σ' st' c'
  obtain ⟨htag, hm⟩ := Option.filter_eq_some_iff.mp ht
  have hx : σ t = x := (Atom.var.inj (hv.2.1 t htag hm)).symm
  obtain ⟨hr, hd⟩ := p02 σ st.held c.held t st.tags w (relClass cx.sig) x y A.held A.distinct hm hx
    A.tags (fun h => hy (mem_live_held h))
  have new : σ' st.tags = y := ite_eq_left rfl
  have old (u : Nat) (hu : u < st.tags) : σ' u = σ u := ite_eq_right (Nat.ne_of_lt hu)
  have src (a : HoldE) (ha : a ∈ st'.held) : a.tag = st.tags ∨ a ∈ st.held := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    split
    · exact .inl rfl
    · exact .inr hb
  have live : st'.held.any (·.tag == st.tags) = true := by
    obtain ⟨a, ha, e⟩ : ∃ a ∈ st.held, a.tag = t := by simpa using hm
    rw [List.any_eq_true]
    exact ⟨_, List.mem_map_of_mem ha, by simp [e]⟩
  have same (a : HoldE) (ha : a ∈ st.held) (e : a.tag = t) : a.val = v.v ∧ a.ty = T x := by
    have h := A.vals a ha
    rw [e, hx] at h
    exact ⟨Option.some.inj (h.1.symm.trans hv.1), h.2.symm⟩
  refine ⟨change_held A hc hr hd ?_ ?_ (A.ledger.trans ?_) ?_ (Nat.le_succ _) ?_, hw, ?_, ?_⟩
  · simp only [rerecord, List.map_map, List.Nodup, List.pairwise_map, Function.comp_def]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp A.unique)
    intro a b ha hb hab
    have h1 := A.tags a ha
    have h2 := A.tags b hb
    simp only [beq_iff_eq]
    split <;> split <;> simp only [ne_eq] <;> omega
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    change evalAtom fr.env (.var (σ' _)) = _ ∧ T (σ' _) = _
    split
    · rename_i e
      simp only [new, hw, (same b hb (beq_iff_eq.mp e)).2, hty, and_self]
    · rw [old _ (A.tags b hb)]
      exact A.vals b hb
  · apply List.Perm.of_eq
    rw [List.flatMap_def, List.flatMap_def, rerecord, List.map_map]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro a ha
    simp only [Function.comp_def, beq_iff_eq]
    split
    · rename_i e
      rw [(same a ha e).1, htok]
    · rfl
  · intro a ha
    rcases src a ha with e | ha'
    · exact e ▸ Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (A.tags a ha')
  · refine ⟨?_, fun _ _ => rfl, fun u _ ev e t => A.envTags u.toNat ev t e⟩
    intro ev d hV below h
    refine ⟨h.1, ?_, ?_⟩
    · intro u hu hmem
      obtain ⟨a, ha, rfl⟩ : ∃ a ∈ st'.held, a.tag = u := by simpa using hmem
      have lt := below a.tag hu
      have ha' := (src a ha).resolve_left (Nat.ne_of_lt lt)
      change d = .var (σ' a.tag)
      rw [old _ lt]
      exact h.2.1 _ hu (List.any_eq_true.mpr ⟨a, ha', by simp⟩)
    · intro z hz hmem
      obtain ⟨a, ha, e⟩ := LRel.any_var hr hmem
      change σ' a.tag = z at e
      rcases src a ha with hnew | ha'
      · rw [hnew, new] at e
        exact absurd (e.symm ▸ hV z hz) hy
      have ea := (old _ (A.tags a ha')).symm.trans e
      have ha0 := LRel.any_tag (t := a.tag) A.held (List.any_eq_true.mpr ⟨a, ha', by simp⟩)
      obtain ⟨u, hu, huσ, hl⟩ := h.2.2 _ (hz.trans (congrArg Atom.var ea.symm)) ha0
      obtain ⟨b, hb, rfl⟩ : ∃ b ∈ st.held, b.tag = u := by simpa [Match.ctx] using hl
      refine ⟨a.tag, hu.trans (congrArg some (A.distinct b hb a ha' huσ)), e, ?_⟩
      exact List.any_eq_true.mpr ⟨a, ha, by simp⟩
  · intro u hu _
    cases hu
    exact congrArg Atom.var new.symm
  · intro z hz _
    cases hz
    exact ⟨st.tags, rfl, new, live⟩

private theorem agree_forget {X : CoreE.Ctx} {gam : Array (Option Atom)} (h : Agree X gam vs)
    (ks : List VarId) : Agree X (forget gam ks) vs := by
  intro u hu a ha
  rw [forget, Array.getElem?_map] at ha
  obtain ⟨val, he, hv⟩ := Option.map_eq_some_iff.mp ha
  apply h u hu a
  rw [he]
  split at hv
  · split at hv <;> first | contradiction | exact congrArg some hv
  · exact congrArg some hv

private theorem bind_one {e : EEntry} {u : EVar} (hb : bindNames e vf [u] = .ok vs) :
    u.toNat < e.vars.size ∧ u ∉ vf ∧ vf ++ [u] = vs := by
  have hlen : [u].eraseDups.length = 1 := rfl
  by_cases hi : u.toNat < e.vars.size <;> by_cases hm : u ∈ vf <;>
    simp [bindNames, List.forIn_cons, hi, hm, bind, Except.bind, throw, throwThe, pure, Except.pure, hlen] at hb
  exact ⟨hi, hm, hb⟩

private theorem arm_bindE (L : Lowered cx ke T W) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret as) (hk : st.kont = .case arms :: k) (hsk : c.sk = .case arms :: sk)
    (hm : (tag, xs, body) ∈ arms) (ks : List VarId) {evs : List EV}
    (args : (xs = [] ∧ ps = [] ∧ evs = []) ∨
      ∃ u y ev, xs = [u] ∧ ps = [y] ∧ evs = [ev] ∧ VAgree (Match.ctx σ st c fr) ev (.var y) ∧ ev.Below st.tags)
    (pc : fr.pc = 0)
    (hw : W fr.block = some { c with
      ctl := .eval body, sk := sk, gam := bindG (forget c.gam ks) xs (ps.map .var) }) :
    ∃ vs', Match cx ke T W eid σ { st with ctl := .eval body, kont := k, env := EEnv.bind st.env xs evs }
      { c with ctl := .eval body, sk := sk, gam := bindG (forget c.gam ks) xs (ps.map .var) } fr vs' := by
  have kr := A.kont
  simp only [KontOk, hc, hk, hsk] at kr
  obtain ⟨vf, sub, kr⟩ := kr
  obtain ⟨_, vk, heq, scope, sub', tail⟩ := case_kont kr (by simp)
  cases heq
  obtain ⟨vs', hb, hbody⟩ := arm_scope scope hm
  have agree := agree_forget (vs := vf) (fun u hu => A.agree u (sub u hu)) ks
  obtain ⟨bound, envTags, fresh, incl⟩ :
      Agree { Match.ctx σ st c fr with envE := EEnv.bind st.env xs evs }
        (bindG (forget c.gam ks) xs (ps.map .var)) vs' ∧
      (∀ (i : Nat) (ev : EV) t, ((EEnv.bind st.env xs evs)[i]?).join = some ev → ev.tag = some t → t < st.tags) ∧
      (∀ u ∈ xs, u ∉ vf) ∧ (∀ u ∈ vf, u ∈ vs') := by
    rcases args with ⟨rfl, rfl, rfl⟩ | ⟨u, y, ev, rfl, rfl, rfl, hva, below⟩
    · have eq : vf = vs' := by simpa using (show vf ++ [] = vs' from Except.ok.inj hb)
      rw [← eq]
      exact ⟨agree, A.envTags, by simp, fun _ h => h⟩
    obtain ⟨hi, fresh, rfl⟩ := bind_one hb
    rw [← A.envESize] at hi
    refine ⟨?_, ?_, by simpa using fresh, fun _ h => List.mem_append_left _ h⟩
    · intro z hz a ha
      by_cases e : u = z
      · subst z
        simp only [List.map_cons, List.map_nil, bindG, Array.getElem?_setIfInBounds, ite_true] at ha
        split at ha
        · cases ha
          exact ⟨ev, by simp [EEnv.bind, hi], hva⟩
        · contradiction
      · have hne := mt UInt32.toNat_inj.mp e
        simp [bindG, hne] at ha
        obtain ⟨val, he, hv⟩ := agree z (by simpa [Ne.symm e] using hz) a ha
        exact ⟨val, (EEnv.get_bind_not_mem (by simp [Ne.symm e])).trans he, hv⟩
    · intro i d t hget ht
      simp only [EEnv.bind, Array.getElem?_setIfInBounds, hi, ite_true] at hget
      split at hget
      · cases hget; exact below t ht
      · exact A.envTags i d t hget ht
  have keep := keeps_bindE (x := Match.ctx σ st c fr) (evs := evs) (V := c.live) (n := st.tags)
    fresh (fun u _ ev e t => A.envTags u.toNat ev t e)
  have dep := A.depth
  rw [hk] at dep
  have tags : ∀ f ∈ k, ∀ ev ∈ f.evs, ev.Below st.tags :=
    fun f hf => A.kontTags f (by rw [hk]; exact List.mem_cons_of_mem _ hf)
  obtain ⟨blk, hblk, hi⟩ := L.blocks _ _ hw
  refine ⟨vs', { A with
    agree := bound
    envTags := envTags
    kontTags := tags
    envESize := (EEnv.size_bind ..).trans A.envESize
    depth := dep
    kont := ⟨vk, fun u hu => incl u (sub' u hu), KontRel.keep keep tail ?_ sub' tags⟩
    code := .inl ⟨blk, hblk, by rw [pc]; exact hi⟩
    ctl := rfl
    todo := fun _ _ e => by cases e
    wellScoped := by intro e he; cases he; exact hbody
    ctlTags := by simp [Ctl.evs] }⟩
  intro z hz
  apply mem_live_sk
  rw [hsk, List.flatMap_cons]
  exact List.mem_append_right _ hz

private theorem unheld (hv : VAgree (Match.ctx σ st c fr) v (.var x))
    (ht : heldTag st.held v = none) (ps : List VarId) : refineS c.held x ps = c.held := by
  have hne (a : Nat × VarId) (ha : a ∈ c.held) : a.2 ≠ x := by
    intro e
    obtain ⟨t, htag, _, hm⟩ := hv.2.2 x rfl (List.any_eq_true.mpr ⟨a, ha, beq_iff_eq.mpr e⟩)
    have h : heldTag st.held v = some t := Option.filter_eq_some_iff.mpr ⟨htag, hm⟩
    rw [ht] at h
    contradiction
  unfold refineS
  split
  · conv => rhs; rw [← List.map_id' c.held]
    exact List.map_congr_left fun a ha => by simp [hne a ha]
  · exact List.filter_eq_self.mpr fun a ha => bne_iff_ne.mpr (hne a ha)

private theorem arm_ret (L : Lowered cx ke T W) (A : Agrees cx ke T W eid σ st c fr vs)
    (hc : c.ctl = .ret [.var x]) (hv : VAgree (Match.ctx σ st c fr) v (.var x))
    (hk : st.kont = .case arms :: k) (hsk : c.sk = .case arms :: sk)
    (he : caseTag v.v = some (tag, ws)) (hf : arms.find? (·.1 == tag) = some (tag, xs, body))
    (shape : (ws = [] ∧ tys = [] ∧ v.v.tokens = []) ∨
      ∃ w, ws = [w] ∧ tys = [relClass cx.sig (T x)] ∧ v.v.tokens = w.tokens)
    (hl : xs.length = tys.length) (hp : ps.length = tys.length) (hty : ∀ yt ∈ ps.zip tys, T yt.1 = yt.2)
    (fresh : ∀ y ∈ ps, y ∉ c.live) (read : ∀ y w, ps = [y] → ws = [w] → evalAtom fr.env (.var y) = some w)
    (pc : fr.pc = 0) (hw : W fr.block = some (armCfg c x xs body sk ps)) :
    let st' := retTo cx.p cx.e st [v]
    st'.status = st.status ∧ st'.store = st.store ∧
      ∃ σ' vs', Match cx ke T W eid σ' st' (armCfg c x xs body sk ps) fr vs' := by
  have hm := List.mem_of_find?_eq_some hf
  let ks := movedVars c.held [.var x]
  have unchanged (ht : heldTag st.held v = none) (ps : List VarId) :
      Agrees cx ke T W eid σ st { c with held := refineS c.held x ps } fr vs := by
    rw [unheld hv ht]; exact A
  rcases shape with ⟨rfl, rfl, tokens⟩ | ⟨w, rfl, rfl, tokens⟩
  · obtain rfl := List.length_eq_zero_iff.mp hl
    obtain rfl := List.length_eq_zero_iff.mp hp
    cases ht : heldTag st.held v with
    | none =>
      simp [retTo, hk, he, hf, ht]
      exact ⟨σ, arm_bindE L (unchanged ht []) hc hk hsk hm ks (.inl ⟨rfl, rfl, rfl⟩) pc hw⟩
    | some t =>
      simp [retTo, hk, he, hf, ht]
      exact ⟨σ, arm_bindE L (drop_held A hc hv ht tokens) hc hk hsk hm ks (.inl ⟨rfl, rfl, rfl⟩) pc hw⟩
  · obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hp
    have hy := fresh y (List.mem_cons_self ..)
    have hval := read y w rfl rfl
    cases ht : heldTag st.held v with
    | none =>
      simp [retTo, hk, he, hf, ht]
      have va : VAgree (Match.ctx σ st { c with held := refineS c.held x [y] } fr) ⟨w, none⟩ (.var y) := by
        rw [unheld hv ht]
        refine ⟨hval, (fun _ e _ => by cases e), ?_⟩
        intro z e hz
        cases e
        obtain ⟨s, hs, he⟩ := List.any_eq_true.mp hz
        exact absurd (mem_live_held (List.mem_map.mpr ⟨s, hs, beq_iff_eq.mp he⟩)) hy
      exact ⟨σ, arm_bindE L (unchanged ht [y]) hc hk hsk hm ks
        (.inr ⟨u, y, _, rfl, rfl, rfl, va, fun _ e => by cases e⟩) pc hw⟩
    | some t =>
      simp [retTo, hk, he, hf, ht]
      obtain ⟨A', va⟩ := full_held A hc hv ht tokens hy (hty (y, _) (List.mem_cons_self ..)) hval
      exact ⟨_, arm_bindE L A' hc hk hsk hm ks
        (.inr ⟨u, y, _, rfl, rfl, rfl, va, by simp [EV.Below]⟩) pc hw⟩

theorem p16 : CasePopGoal := by
  rintro cx ke T W eid es h σ st tr c fr vs ⟨s, tr'⟩ S M hs htr hr hstore hrun hn ⟨v, arms, k, hret, hk⟩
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
  obtain ⟨hend, x, tags, armsK, rfl, hedge, ht, hl, ha⟩ := impl_case hi hc hsk
  have hv : VAgree (Match.ctx σ st c fr) v (.var x) := by cases vals; assumption
  have ev : evalAtom fr.env (.var x) = some v.v := hv.1
  have hblk : fr.blk (kprog cx es) = blk := by simp [CoreK.Frame.blk, Program.entry, M.entry, S.entry, hb]
  have hpc : ¬ fr.pc < blk.stmts.size := by simpa using List.drop_eq_nil_iff.mp hend
  change SimRel cx ke T W eid (tE cx.p cx.e h (st, tr)) (tK (kprog cx es) h (s, tr))
  rw [tE_quiet hrun (by simp [eventE, hret]) (by simp [waitsE, hret]),
      tK_quiet hr (by simp [eventK, hr, hs, hblk, hpc, hedge]) (by simp [waitsK, hr, hs, hblk, hpc, hedge])]
  simp only [stepE, hrun, hret, step, hr, hs, hblk, hpc, dite_false, execEdge, hedge, ev, Option.map_some]
  cases he : caseTag v.v with
  | none =>
    simp [SimRel, retTo, hk, he, State.stuck, CoreK.State.stuck, hstore]
  | some p =>
    obtain ⟨tag, ws⟩ := p
    have rel := find_case tag hl (fun aa hm => by
      obtain ⟨_, _, _, _, _, e, _⟩ := ha aa hm
      exact e)
    generalize hK : armsK.find? (·.tag == tag) = a, hE : arms.find? (·.1 == tag) = b at rel
    cases rel with
    | none =>
      simp [SimRel, retTo, hk, he, hE, findArm, hK, State.stuck, CoreK.State.stuck, hstore]
    | @some arm b pair =>
      obtain ⟨tag', xs, body⟩ := b
      have eq : tag' = tag := by simpa using List.find?_some hE
      subst tag'
      obtain ⟨tys, lookup, hxs, zs, ps, _, hz, args, zl, pl, ty, zf, pf, _, _, hp, hw⟩ := ha _ pair
      have shape := payload ht lookup he
      have len : zs.length = ws.length ∧ (ws = [] ∨ ∃ w, ws = [w]) := by
        rw [zl]
        rcases shape with ⟨rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ <;> simp
      obtain ⟨fr', take, block, pc, A, hv', read⟩ :=
        arm_bindK S M hc hv hb hedge (List.mem_of_find?_eq_some hK) hz args zf pf hp len.1 len.2
      rw [← block] at hw
      obtain ⟨status, store, σ', vs', m⟩ :=
        arm_ret S.lowered A hc hv' hk hsk he hE shape hxs pl ty pf read pc hw
      simp only [findArm, List.find?_toArray, hK, take]
      exact ⟨rfl, status.trans hrun, store.trans hstore.symm,
        fun _ => ⟨_, fr', rfl, Or.inl ⟨σ', vs', m⟩⟩⟩

end CoreE.Problems
