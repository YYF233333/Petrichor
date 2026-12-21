import Problems.Goals

namespace CoreE.Problems
open CoreK

private theorem bind_ok {α β : Type} {m : GenM α} {f : α → GenM β} {s s' : GS} {y : β}
    (h : (m >>= f) s = .ok (y, s')) : ∃ x t, m s = .ok (x, t) ∧ f x t = .ok (y, s') := by
  simp only [bind, StateT.bind] at h
  cases hm : m s with
  | error e => simp [hm, Except.bind] at h
  | ok p => exact ⟨p.1, p.2, rfl, by simpa [hm, Except.bind] using h⟩

private theorem pure_ok {α : Type} {x y : α} {s s' : GS}
    (h : (pure x : GenM α) s = .ok (y, s')) : x = y ∧ s = s' := by
  exact Prod.mk.inj (Except.ok.inj h)

private theorem map_read {α β : Type} {f : α → GenM β} {s s' : GS} {xs : List α} {ys : List β}
    (g : α → β) (hf : ∀ x y t, f x s = .ok (y, t) → y = g x ∧ t = s)
    (h : xs.mapM f s = .ok (ys, s')) : ys = xs.map g ∧ s' = s := by
  induction xs generalizing ys with
  | nil =>
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y, t, hy, h1⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := hf _ _ _ hy
    obtain ⟨zs, u, hz, h2⟩ := bind_ok h1
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    obtain ⟨rfl, rfl⟩ := ih hz
    exact ⟨rfl, rfl⟩

private def atomType (cx : LCx) (s : GS) : Atom → TyId
  | .var v => s.T v
  | .lit l => litTy cx.sig l

private theorem read_atom (cx : LCx) (s : GS) (a : Atom) (t : TyId) (s' : GS)
    (h : atomTy cx a s = .ok (t, s')) : t = atomType cx s a ∧ s' = s := by
  cases a with
  | var v => exact Prod.mk.inj (Except.ok.inj h.symm)
  | lit l =>
    simp only [atomTy] at h
    split at h
    · contradiction
    · exact Prod.mk.inj (Except.ok.inj h.symm)

private theorem rec_eq {r' r : OutRec} (h : (r' == r) = true) : r' = r := by
  cases r'; cases r
  change (_ == _ && (_ == _ && (_ == _ && _ == _))) = true at h
  simpa using h

private theorem out_run {cx : LCx} {c : Cfg} {as : List Atom} {b : BlockId} {live0 : List Atom}
    {k : List SFrame} {s s' : GS} {ss : List Stmt} {ed : Edge}
    (hc : c.ctl = .ret as) (hk : c.sk = .out b live0 :: k) (hb : b.toNat < s.outs.size)
    (hg : gen cx c s = .ok ((ss, ed), s')) :
    let live := outLive (fun v => cx.sig.owns (s.T v)) c.held live0
    let args := outArgs c.held live as
    ∃ holds, holdPositions c.held live args = some holds ∧
      ss = [] ∧ ed = .jump { block := b, args := args.toArray } ∧
      let r : OutRec := ⟨atomVars live, as.map (atomType cx s), (hiddenOf c.held live as).map s.T, holds⟩
      s'.outs[b.toNat]? = some (some r) ∧
      (s' = s ∨ s' = { s with outs := s.outs.set! b.toNat (some r) }) := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  simp only at hc hk; subst hc hk
  rw [gen.eq_def] at hg
  obtain ⟨st, t, hst, h₁⟩ := bind_ok hg
  clear hg
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hst)
  dsimp only at h₁
  generalize hp : holdPositions _ _ _ = op at h₁
  cases op with
  | none => contradiction
  | some holds =>
    refine ⟨holds, hp, ?_⟩
    obtain ⟨ts, t, ht, h₂⟩ := bind_ok h₁
    obtain ⟨rfl, he⟩ := map_read _ (read_atom cx s) ht
    subst t
    obtain ⟨hs, u, hu, h₃⟩ := bind_ok h₂
    obtain ⟨rfl, he⟩ := map_read s.T (fun _ _ _ h => Prod.mk.inj (Except.ok.inj h.symm)) hu
    subst u
    obtain ⟨st, t, hst, h₄⟩ := bind_ok h₃
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hst)
    cases hr0 : s.outs[b.toNat]?.join with
    | none =>
      simp only [hr0] at h₄
      obtain ⟨heq, rfl⟩ := Prod.mk.inj (Except.ok.inj h₄)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨rfl, rfl, ?_, .inr rfl⟩
      simp [Array.set!_eq_setIfInBounds, hb, GS.T, hiddenOf]
    | some r0 =>
      simp only [hr0] at h₄
      obtain ⟨_, t, hn, h₅⟩ := bind_ok h₄
      unfold need at hn
      split at hn
      · rename_i he
        obtain ⟨_, rfl⟩ := pure_ok hn
        obtain ⟨heq, rfl⟩ := pure_ok h₅
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rw [rec_eq he] at hr0
        exact ⟨rfl, rfl, Option.join_eq_some_iff.mp hr0, .inl rfl⟩
      · contradiction

/-- Each recorded position points back to its held variable, so distinct holdings cannot share a position. -/
private theorem positions_ok {held : List (Nat × VarId)} {live args : List Atom}
    {holds : List (Nat × Nat)} (hn : (held.map (·.2)).Nodup)
    (hp : holdPositions held live args = some holds) :
    (holds.map (·.2)).Nodup ∧
    ∀ li ∈ holds, ∃ x ∈ held.map (·.2), (live ++ args)[li.2]? = some (.var x) := by
  induction held generalizing holds with
  | nil =>
    simp [holdPositions] at hp
    simp [hp]
  | cons p held ih =>
    rcases p with ⟨l, x⟩
    rw [List.map_cons, List.nodup_cons] at hn
    simp only [holdPositions, List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
    obtain ⟨li, hli, rest, hrest, rfl⟩ := hp
    obtain ⟨nd, hget⟩ := ih hn.2 hrest
    split at hli
    · obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hli
      obtain ⟨hlt, he, _⟩ := List.idxOf?_eq_some_iff.mp hi
      have h : (live ++ args)[i]? = some (.var x) := List.getElem?_eq_some_iff.mpr ⟨hlt, he⟩
      rw [List.map_cons, List.nodup_cons]
      refine ⟨⟨?_, nd⟩, ?_⟩
      · intro hm
        obtain ⟨p, hpm, heq⟩ := List.mem_map.mp hm
        obtain ⟨y, hy, hyi⟩ := hget p hpm
        rw [heq, h] at hyi
        exact hn.1 ((Atom.var.inj (Option.some.inj hyi)).symm ▸ hy)
      · intro p hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨x, List.mem_cons_self, h⟩
        · obtain ⟨y, hy, hyi⟩ := hget p hm
          exact ⟨y, List.mem_cons_of_mem _ hy, hyi⟩
    · contradiction

private theorem args_typed {T : VarId → TyId} {cx : LCx} {s : GS} {args : List Atom}
    (h : ∀ v, Atom.var v ∈ args → T v = s.T v) :
    VarsTyped T args (args.map (atomType cx s)) := by
  refine ⟨by simp, ?_⟩
  have hz : args.zip (args.map (atomType cx s)) = args.map (fun a => (a, atomType cx s a)) := by
    simpa using List.zip_map' (f := id) (g := atomType cx s) (l := args)
  rw [hz]
  intro p hp x he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  change a = .var x at he
  subst a
  exact h x ha

private theorem out_step (hf : GenFreshGoal) {cx : LCx} {c : Cfg} {as : List Atom}
    {b : BlockId} {live0 : List Atom} {k : List SFrame}
    (hc : c.ctl = .ret as) (hk : c.sk = .out b live0 :: k) : GenOk cx c := by
  intro s ss ed s' hok hw _ hg
  obtain ⟨hb, vs, rfl, hv⟩ := hw.outs b live0 (by rw [hk]; exact List.mem_cons_self)
  have hvs (v : VarId) (h : v ∈ vs) : v.toNat < s.names.size := by
    apply hw.kept
    simp [Cfg.kept, Cfg.live, List.mem_eraseDups, hk, SFrame.vars, atomVars_map_var, h]
  let keep := fun v => !cx.sig.owns (s.T v) || c.held.any (·.2 == v)
  let live := outLive (fun v => cx.sig.owns (s.T v)) c.held (vs.map .var)
  have hl : live = (vs.filter keep).map .var := List.filter_map
  let hidden := hiddenOf c.held live as
  let args := outArgs c.held live as
  obtain ⟨reach, sized, _⟩ := hf cx c s ss ed s' hok.toSized hg
  obtain ⟨holds, hp, rfl, rfl, hr, hs⟩ := out_run hc hk (by rw [hok.outs]; exact hb) hg
  let r : OutRec := ⟨atomVars live, as.map (atomType cx s), hidden.map s.T, holds⟩
  change s'.outs[b.toNat]? = some (some r) at hr
  change holdPositions c.held live args = some holds at hp
  have hrec : r.Ok s.names.size := by
    obtain ⟨hd, hget⟩ := positions_ok hw.held hp
    have hu : r.uses = vs.filter keep := by simp only [r, hl, atomVars_map_var]
    refine ⟨?_, hu.symm ▸ List.Pairwise.filter keep hv, hd, ?_⟩
    · rw [hu]
      exact fun v h => hvs v (List.mem_filter.mp h).1
    · intro li hm
      obtain ⟨x, _, hx⟩ := hget li hm
      have hi := (List.getElem?_eq_some_iff.mp hx).choose
      have he : live.length = r.uses.length := by rw [hu, hl, List.length_map]
      simp only [List.length_append, he, args, outArgs, List.length_map] at hi
      simpa only [r, hidden, List.length_map, Nat.add_assoc] using hi
  have hcfg : s'.cfgs = s.cfgs := by rcases hs with rfl | rfl <;> rfl
  refine ⟨⟨sized, ?_⟩, fun sf hkeep pend => ⟨?_, ?_⟩⟩
  · intro i q hi
    rcases hs with rfl | rfl
    · exact hok.recs i q hi
    by_cases h : b.toNat = i
    · subst i
      rw [hr] at hi
      cases hi
      exact hrec
    · apply hok.recs i q
      simpa [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, h] using hi
  · have hgrows := reach.toGrows.trans hkeep.toGrows
    have ht (v : VarId) (hm : v ∈ vs) := hgrows.T_eq hok.toSized (hvs v hm)
    have hlive : live = outLive (fun v => cx.sig.owns (sf.T v)) c.held (vs.map .var) := by
      unfold live outLive
      apply List.filter_congr
      intro a ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
      simp [ht v hv]
    obtain ⟨co, ps, hwco, hparams, htys, nd, fresh, hctl, hheld⟩ :=
      pend b _ (by rw [hk]; exact List.mem_cons_self) r (hkeep.outs _ _ hr)
    have hty : ps.map sf.T = args.map (atomType cx s) := by
      rw [htys]
      simp only [args, outArgs, List.map_append, List.map_map]
      rfl
    have hlen : ps.length = args.length := by simpa using congrArg List.length hty
    refine .out hc hk hlive hwco hparams hlen (by rw [hp]; simp) ?_ ?_ fresh nd ?_
    · simpa only [r, List.length_map] using hctl
    · rw [hheld]
      rw [hl] at hp
      simp only [r, hl, atomVars_map_var]
      exact mergeHeld_eq_outHeld _ _ hlen hp
    · rw [hty]
      apply args_typed
      intro v hm
      apply hgrows.T_eq hok.toSized
      apply hw.kept
      rcases List.mem_append.mp hm with ha | hh
      · have hm := mem_atomVars.mpr ha
        simp [Cfg.kept, Cfg.live, List.mem_eraseDups, hc, SCtl.vars, hm]
      · obtain ⟨x, hx, he⟩ := List.mem_map.mp hh
        obtain rfl := Atom.var.inj he
        have hm := (List.mem_filter.mp hx).1
        simp only [Cfg.kept, Cfg.live, List.mem_eraseDups, List.mem_append, hm, or_true, true_or]
  · intro i co hi he
    rw [hcfg, Array.getElem?_eq_none (by rw [hok.cfgs]; exact hi)] at he
    contradiction

private def scrutinee (c : Cfg) (x : Expr) (arms : List (String × List EVar × Expr)) (b : BlockId) : Cfg :=
  { c with ctl := .eval x, sk := [.case arms, .out b ((caseBase c x).live.map .var)] }

private def resume (base : Cfg) (r : OutRec) (rs hs : List VarId) : Cfg :=
  { base with ctl := .ret (rs.map .var), held := mergeHeld r (r.uses ++ rs ++ hs),
              gam := forget base.gam (base.live.filter (!r.uses.contains ·)) }

private def install (t : GS) (b : BlockId) (blk : Block) (co : Cfg) : GS :=
  { t with blocks := t.blocks.set! b.toNat blk, cfgs := t.cfgs.set! b.toNat (some co) }

private theorem case_run {cx : LCx} {c : Cfg} {x : Expr} {arms : List (String × List EVar × Expr)}
    {s s' : GS} {ss : List Stmt} {ed : Edge}
    (hc : c.ctl = .eval (.case x arms)) (hg : gen cx c s = .ok ((ss, ed), s')) :
    ∃ b s₀ s₁, reserve "out" s = .ok (b, s₀) ∧
      gen cx (scrutinee c x arms b) s₀ = .ok ((ss, ed), s₁) ∧
      (s₁.outs[b.toNat]?.join = none ∧ s' = s₁ ∨
       ∃ r : OutRec, ∃ rs sr hs sp t blk,
        s₁.outs[b.toNat]? = some (some r) ∧
        r.tys.mapM (fresh "r") s₁ = .ok (rs, sr) ∧ r.hide.mapM (fresh "h") sr = .ok (hs, sp) ∧
        let co := resume (caseBase c x) r rs hs
        gen cx co sp = .ok ((blk.stmts.toList, blk.edge), t) ∧
        blk.params.toList = (rs ++ hs).map (fun v => (v, sp.T v)) ∧ s' = install t b blk co) := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  simp only at hc; subst hc
  rw [gen.eq_def] at hg
  obtain ⟨b, s₀, hb, h₁⟩ := bind_ok hg
  clear hg
  obtain ⟨body, s₁, hx, h₂⟩ := bind_ok h₁
  obtain ⟨st, t, hst, h₃⟩ := bind_ok h₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hst)
  cases hr : s₁.outs[b.toNat]?.join with
  | none =>
    simp only [hr] at h₃
    obtain ⟨rfl, rfl⟩ := pure_ok h₃
    exact ⟨b, s₀, s₁, hb, hx, .inl ⟨hr, rfl⟩⟩
  | some r =>
    simp only [hr] at h₃
    obtain ⟨rs, sr, hrs, h₄⟩ := bind_ok h₃
    obtain ⟨hs, sp, hhs, h₅⟩ := bind_ok h₄
    obtain ⟨ps, u, hps, h₆⟩ := bind_ok h₅
    unfold typed at hps
    obtain ⟨rfl, he⟩ := map_read (fun v => (v, sp.T v)) (fun _ _ _ h => Prod.mk.inj (Except.ok.inj h.symm)) hps
    subst u
    obtain ⟨⟨ss', ed'⟩, t, hco, h₇⟩ := bind_ok h₆
    obtain ⟨he, he'⟩ := Prod.mk.inj (Except.ok.inj h₇)
    change body = (ss, ed) at he
    subst body
    refine ⟨b, s₀, s₁, hb, hx, .inr ⟨r, rs, sr, hs, sp, t, _, Option.join_eq_some_iff.mp hr,
      hrs, hhs, ?_, ?_, he'.symm⟩⟩
    · simpa only [resume, List.toList_toArray] using hco
    · exact List.toList_toArray

private structure NewVars (s t : GS) (vs : List VarId) (ts : List TyId) : Prop where
  ok : t.Ok
  grows : Grows s t
  blocks : t.blocks = s.blocks
  cfgs : t.cfgs = s.cfgs
  outs : t.outs = s.outs
  bounds : ∀ v ∈ vs, s.names.size ≤ v.toNat ∧ v.toNat < t.names.size
  nodup : vs.Nodup
  types : vs.map t.T = ts

private theorem NewVars.append {s t u : GS} {vs ws : List VarId} {ts us : List TyId}
    (a : NewVars s t vs ts) (b : NewVars t u ws us) : NewVars s u (vs ++ ws) (ts ++ us) := by
  refine ⟨b.ok, a.grows.trans b.grows, b.blocks.trans a.blocks, b.cfgs.trans a.cfgs,
    b.outs.trans a.outs, ?_, List.nodup_append.mpr ⟨a.nodup, b.nodup, ?_⟩, ?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact ⟨(a.bounds v h).1, Nat.lt_of_lt_of_le (a.bounds v h).2 b.grows.names_le⟩
    · exact ⟨Nat.le_trans a.grows.names_le (b.bounds v h).1, (b.bounds v h).2⟩
  · rintro v hv _ hw rfl
    exact Nat.not_le_of_lt (a.bounds v hv).2 (b.bounds v hw).1
  · rw [List.map_append, b.types, ← a.types]
    exact congrArg (· ++ us) (List.map_congr_left fun v h => b.grows.T_eq a.ok.toSized (a.bounds v h).2)

private theorem fresh_list {s t : GS} {vs : List VarId} {ts : List TyId} {hint : String}
    (hok : s.Ok) (h : ts.mapM (fresh hint) s = .ok (vs, t)) : NewVars s t vs ts := by
  induction ts generalizing s vs with
  | nil =>
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨hok, ⟨by simp, by simp, Nat.le_refl _, fun _ _ h => h⟩, rfl, rfl, rfl, by simp, by simp, rfl⟩
  | cons ty ts ih =>
    rw [List.mapM_cons] at h
    obtain ⟨v, u, hf, h₁⟩ := bind_ok h
    obtain ⟨ws, t', hw, h₂⟩ := bind_ok h₁
    obtain ⟨rfl, rfl⟩ := pure_ok h₂
    have a : NewVars s u [v] [ty] := by
      obtain ⟨_, hv, rfl⟩ := fresh_ok hf
      refine ⟨⟨⟨by simp [hok.tys], hok.outs, hok.cfgs⟩, ?_⟩, ⟨by simp, by simp, by simp, fun _ _ h => h⟩,
        rfl, rfl, rfl, ?_, by simp, ?_⟩
      · intro i r hr
        have hr' := hok.recs i r hr
        exact { hr' with uses := fun v hv => by simpa using Nat.lt_succ_of_lt (hr'.uses v hv) }
      · simp [hv]
      · simp [GS.T, hv, ← hok.tys]
    exact a.append (ih a.ok hw)

private theorem forget_vars {gam : Array (Option Atom)} {ks : List VarId} {v : VarId}
    (h : v ∈ atomVars ((forget gam ks).toList.filterMap id)) :
    v ∈ atomVars (gam.toList.filterMap id) := by
  simp only [mem_atomVars, forget, Array.toList_map, List.mem_filterMap, List.mem_map, id_eq] at h ⊢
  obtain ⟨_, ⟨a, ha, rfl⟩, he⟩ := h
  refine ⟨a, ha, ?_⟩
  split at he
  · split at he <;> simp_all
  · exact he

private theorem wf_ret {s : GS} {c : Cfg} (hw : WF c s) (ks rs : List VarId)
    (held : List (Nat × VarId)) (nd : (held.map (·.2)).Nodup)
    (hh : ∀ v ∈ held.map (·.2), v.toNat < s.names.size)
    (hr : ∀ v ∈ rs, v.toNat < s.names.size) :
    WF { c with gam := forget c.gam ks, ctl := .ret (rs.map .var), held } s := by
  refine ⟨fun v hv => ?_, hw.joins, nd, hw.outs⟩
  have h := hw.kept v
  simp only [Cfg.kept, Cfg.live, List.mem_eraseDups, List.mem_append, SCtl.vars, atomVars_map_var] at hv h
  grind only [forget_vars]

private theorem wf_base {s : GS} {c : Cfg} (hw : WF c s) (x : Expr) : WF (caseBase c x) s := by
  unfold caseBase
  refine wf_ret hw _ [] _ (List.Pairwise.sublist (List.filter_sublist.map _) hw.held) ?_ (by simp)
  intro v hv
  have hm := (List.filter_sublist.map _).subset hv
  apply hw.kept
  simp only [Cfg.kept, Cfg.live, List.mem_eraseDups, List.mem_append, hm, or_true, true_or]

private theorem distinct (vs : List VarId) : vs.eraseDups.Nodup := by
  match vs with
  | [] => simp
  | v :: vs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], distinct _⟩
termination_by vs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem wf_scrutinee {s : GS} {c : Cfg} {x : Expr} {arms : List (String × List EVar × Expr)}
    {b : BlockId} (hw : WF c s) (hb : b.toNat < s.blocks.size) : WF (scrutinee c x arms b) s := by
  refine ⟨fun v hv => ?_, hw.joins, hw.held, fun ob l ho => ?_⟩
  · rw [Cfg.kept, List.mem_append, Cfg.live, List.mem_eraseDups] at hv
    simp only [scrutinee, List.mem_append, List.flatMap_cons,
      SFrame.vars, List.nil_append, List.flatMap_nil, List.append_nil, SCtl.vars, atomVars_map_var] at hv
    rcases hv with (h | h) | h
    · apply hw.kept
      simp only [Cfg.kept, Cfg.live, List.mem_eraseDups, List.mem_append]
      exact .inl (.inl (.inl h))
    · exact (wf_base hw x).kept v (List.mem_append_left _ h)
    · exact hw.kept v (List.mem_append_right _ h)
  · simp only [scrutinee, List.mem_cons, SFrame.out.injEq, List.not_mem_nil, or_false, false_or,
      reduceCtorEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact ⟨hb, _, rfl, distinct _⟩

private theorem wf_resume {s sp : GS} {base : Cfg} {r : OutRec} {rs hs : List VarId}
    (hw : WF base s) (hr : r.Ok s.names.size) (a : NewVars s sp (rs ++ hs) (r.tys ++ r.hide)) :
    WF (resume base r rs hs) sp := by
  let vs := r.uses ++ rs ++ hs
  have hn : vs.Nodup := by
    rw [show vs = r.uses ++ (rs ++ hs) from List.append_assoc ..]
    refine List.nodup_append.mpr ⟨hr.nodup, a.nodup, ?_⟩
    rintro v hv _ hm rfl
    exact Nat.not_le_of_lt (hr.uses v hv) (a.bounds v hm).1
  have pos (p) (h : p ∈ r.holds) : p.2 < vs.length := by
    have hl := congrArg List.length a.types
    simp only [List.length_map, List.length_append] at hl
    have := hr.pos p h
    simp only [vs, List.length_append]
    omega
  refine wf_ret (hw.mono a.grows.names_le a.grows.blocks) _ rs _ ?_ ?_
    (fun v hv => (a.bounds v (List.mem_append_left _ hv)).2)
  · simp only [mergeHeld, List.map_map, Function.comp_def, List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp hr.holds)
    intro p q hp hq hne he
    change vs.getD p.2 0 = vs.getD q.2 0 at he
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (pos p hp),
      List.getElem?_eq_getElem (pos q hq), Option.getD_some] at he
    exact hne (hn.eq_of_getElem_eq (pos p hp) (pos q hq) he)
  · intro v hv
    rw [mergeHeld, List.map_map] at hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    have hm : vs.getD p.2 0 ∈ vs := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (pos p hp), Option.getD_some]
      exact List.getElem_mem _
    change (vs.getD p.2 0).toNat < sp.names.size
    rw [show vs = r.uses ++ (rs ++ hs) from List.append_assoc ..] at hm ⊢
    rcases List.mem_append.mp hm with h | h
    · exact Nat.lt_of_lt_of_le (hr.uses _ h) a.grows.names_le
    · exact (a.bounds _ h).2

private theorem reserve_ok {s t : GS} {b : BlockId} (hok : s.Ok)
    (h : reserve "out" s = .ok (b, t)) :
    t.Ok ∧ b.toNat = s.blocks.size ∧ t.blocks.size = b.toNat + 1 ∧
    t.names.size = s.names.size ∧ t.cfgs[b.toNat]? = some none := by
  by_cases hlt : noRef.toNat ≤ s.blocks.size
  · simp [reserve, hlt, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, Except.bind, pure, Except.pure] at h
  · simp [reserve, hlt, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, pure,
      StateT.pure, Except.bind, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    have hl : s.blocks.size < 4294967296 := by simp [noRef] at hlt; omega
    have hb : (UInt32.ofNat s.blocks.size).toNat = s.blocks.size := by simp [Nat.mod_eq_of_lt hl]
    refine ⟨⟨⟨hok.tys, by simp [hok.outs], by simp [hok.cfgs]⟩, ?_⟩, hb, by simp [hb], rfl, ?_⟩
    · intro i r hr
      simp only [Array.getElem?_push] at hr
      split at hr
      · cases hr
      · exact hok.recs i r hr
    · rw [hb, ← hok.cfgs]
      exact Array.getElem?_push_size

private theorem earlier {α : Type} {xs ys : Array α} {i : Nat} (hp : xs.toList <+: ys.toList)
    (hi : i < xs.size) : ys[i]? = xs[i]? := by
  rw [← Array.getElem?_toList, ← Array.getElem?_toList (xs := xs)]
  have hl : i < xs.toList.length := by simpa using hi
  exact (List.prefix_iff_getElem?.mp hp i hl).trans (List.getElem?_eq_getElem hl).symm

/-- A later call cannot change a merge record above all of its frame targets. -/
private theorem above_frames (hf : GenFreshGoal) {cx : LCx} {c : Cfg} {lo : Nat} {s t : GS}
    {ss : List Stmt} {ed : Edge} (hok : s.Ok) (hg : gen cx c s = .ok ((ss, ed), t))
    (below : ∀ b l, SFrame.out b l ∈ c.sk → b.toNat < lo) :
    Grows s t ∧ Same lo s.blocks.size s t := by
  obtain ⟨hr, _, changed, _⟩ := hf _ _ _ _ _ _ hok.toSized hg
  refine ⟨hr.toGrows, fun i hl hi => ⟨earlier hr.blocksPre hi,
    earlier hr.cfgsPre (by rw [hok.cfgs]; exact hi), ?_⟩⟩
  apply Classical.byContradiction
  intro h
  obtain ⟨b, l, hm, rfl⟩ := changed i hi h
  exact Nat.not_le_of_lt (below b l hm) hl

private theorem install_ok {t : GS} {b : BlockId} (blk : Block) (co : Cfg) (ht : t.Ok)
    (hb : b.toNat < t.blocks.size) :
    let u := install t b blk co
    u.Ok ∧ Grows t u ∧ u.blocks.size = t.blocks.size ∧ u.blocks[b.toNat]? = some blk ∧
    u.cfgs[b.toNat]? = some (some co) ∧ Same (b.toNat + 1) t.blocks.size t u := by
  have hsize : (install t b blk co).blocks.size = t.blocks.size := by
    simp [install, Array.set!_eq_setIfInBounds]
  refine ⟨⟨⟨ht.tys, ht.outs.trans hsize.symm, ?_⟩, ht.recs⟩,
    ⟨by simp [install], by simp [install], Nat.le_of_eq hsize.symm, fun _ _ h => h⟩,
    hsize, ?_, ?_, fun i hi _ => ?_⟩
  · simp [install, Array.set!_eq_setIfInBounds, ht.cfgs]
  · simp [install, Array.set!_eq_setIfInBounds, hb]
  · simp [install, Array.set!_eq_setIfInBounds, ht.cfgs, hb]
  · have hn : b.toNat ≠ i := Nat.ne_of_lt hi
    simp [install, Array.set!_eq_setIfInBounds, hn]

private def Recorded (cx : LCx) (sf : GS) (lo : Nat) (t : GS) : Prop :=
  ∀ i co, lo ≤ i → t.cfgs[i]? = some (some co) →
    ∃ blk, t.blocks[i]? = some blk ∧ Impl cx (sf.entry cx) sf.T sf.W co blk.stmts.toList blk.edge

private theorem recorded_at {cx : LCx} {sf s t : GS} {lo i : Nat} {co : Cfg}
    (h : Recorded cx sf lo s) (same : Same lo s.blocks.size s t)
    (hl : lo ≤ i) (hi : i < s.blocks.size) (he : t.cfgs[i]? = some (some co)) :
    ∃ blk, t.blocks[i]? = some blk ∧ Impl cx (sf.entry cx) sf.T sf.W co blk.stmts.toList blk.edge := by
  obtain ⟨hb, hc, _⟩ := same i hl hi
  rw [hb]
  exact h i co hl (hc.symm.trans he)

private theorem case_step (hf : GenFreshGoal) {cx : LCx} {c : Cfg} {x : Expr}
    {arms : List (String × List EVar × Expr)} (hc : c.ctl = .eval (.case x arms))
    (ih : ∀ c', GenLt cx c' c → GenOk cx c') : GenOk cx c := by
  intro s ss ed s' hok hw _ hg
  obtain ⟨b, s₀, s₁, hb, hx, rest⟩ := case_run hc hg
  obtain ⟨ok₀, index, size₀, names, empty⟩ := reserve_ok hok hb
  have lo : s.blocks.size ≤ s₀.blocks.size := by omega
  have hw₀ : WF (scrutinee c x arms b) s₀ :=
    wf_scrutinee (hw.mono (Nat.le_of_eq names.symm) lo) (by omega)
  have lt₀ : GenLt cx (scrutinee c x arms b) c := by
    simp only [GenLt, Prod.lex_def, scrutinee, Cfg.msr, hc, SCtl.sz, skSz, SFrame.sz, Expr.sz]
    omega
  obtain ⟨ok₁, rec₁⟩ := ih _ lt₀ _ _ _ _ ok₀ hw₀ (by simp [CtlOk, scrutinee]) hx
  have reach := (hf _ _ _ _ _ _ ok₀.toSized hx).1
  have hi := reach.blocks
  have bound : b.toNat < s₁.blocks.size := by omega
  let base := caseBase c x
  -- The scrutinee has just one merge frame. Its owner must supply both MergeOk and the base for SStep.case.
  have finish (sf : GS) (keep : Keep s₀ s₁ sf) (merge : MergeOk cx sf b (base.live.map .var))
      (same : ∀ co, sf.W b.toNat = some co → SameBase co base) :
      Impl cx (sf.entry cx) sf.T sf.W c ss ed ∧ Recorded cx sf s₀.blocks.size s₁ := by
    have pend : Pend cx (scrutinee c x arms b) sf := by
      intro ob l hm
      simp [scrutinee] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact merge
    obtain ⟨impl, blocks⟩ := rec₁ sf keep pend
    exact ⟨.silent (.case hc rfl same) impl, blocks⟩
  rcases rest with ⟨noneSet, rfl⟩ | ⟨r, rs, sr, hs, sp, t, blk, hr, hrs, hhs, hco, params, rfl⟩
  · refine ⟨ok₁, fun sf hk _ => ?_⟩
    have noCfg := (earlier reach.cfgsPre (i := b.toNat) (by rw [ok₀.cfgs]; omega)).trans empty
    obtain ⟨_, hc', ho'⟩ := hk.same b.toNat (Nat.le_of_eq index.symm) bound
    have noW : sf.W b.toNat = none := by rw [GS.W, hc', noCfg]; rfl
    have merge : MergeOk cx sf b (base.live.map .var) := by
      intro r h
      rw [ho', ← Option.join_eq_some_iff, noneSet] at h
      contradiction
    obtain ⟨impl, blocks⟩ := finish sf ⟨hk.toGrows, hk.same.mono lo (Nat.le_refl _)⟩
      merge (by intro co h; rw [noW] at h; contradiction)
    refine ⟨impl, fun i co hil he => blocks i co ?_ he⟩
    by_cases eq : i = b.toNat
    · rw [eq, noCfg] at he
      cases he
    · omega
  · let co := resume base r rs hs
    have ar := fresh_list ok₁ hrs
    have a := ar.append (fresh_list ar.ok hhs)
    have sizep : sp.blocks.size = s₁.blocks.size := congrArg Array.size a.blocks
    have hw₁ : WF base s₁ :=
      (wf_base hw x).mono (by have := reach.toGrows.names_le; omega) (by omega)
    have hwco : WF co sp := wf_resume hw₁ (ok₁.recs _ _ hr) a
    have ltco : GenLt cx co c := by
      simp only [GenLt, Prod.lex_def, co, resume, base, caseBase, Cfg.msr, hc, SCtl.sz, Expr.sz]
      omega
    obtain ⟨okt, rec₂⟩ := ih _ ltco _ _ _ _ a.ok hwco (by simp [CtlOk, co, resume]) hco
    obtain ⟨grow, samep⟩ := above_frames hf (lo := s₀.blocks.size) a.ok hco
      (fun ob l hm => Nat.lt_of_lt_of_le (hw.outs ob l hm).1 lo)
    have le := grow.blocks
    obtain ⟨oku, gu, sizeu, setblk, setcfg, sameu⟩ := install_ok blk co okt (by omega : b.toNat < t.blocks.size)
    let u := install t b blk co
    -- The reservation precedes both calls. Installing it leaves both ranges of generated blocks intact.
    have same₁ : Same s₀.blocks.size s₁.blocks.size s₁ u := by
      have eq : Same s₀.blocks.size s₁.blocks.size s₁ sp := by
        intro i _ _
        rw [a.blocks, a.cfgs, a.outs]
        exact ⟨rfl, rfl, rfl⟩
      exact (eq.trans (samep.mono (Nat.le_refl _) (by omega))).trans (sameu.mono (by omega) (by omega))
    have same₂ : Same sp.blocks.size t.blocks.size t u := sameu.mono (by omega) (Nat.le_refl _)
    refine ⟨oku, fun sf hk pend => ?_⟩
    change Keep s (install t b blk co) sf at hk
    have keep₁ : Keep s₀ s₁ sf :=
      hk.inner (a.grows.trans (grow.trans gu)) same₁ lo (by omega)
    have keep₂ : Keep sp t sf := hk.inner gu same₂ (by omega) (by omega)
    obtain ⟨hblk, hcfg, _⟩ := hk.same b.toNat (Nat.le_of_eq index.symm) (by omega)
    have hw' : sf.W b.toNat = some co := by rw [GS.W, hcfg, setcfg]; rfl
    have ht (v) (hv : v ∈ rs ++ hs) := (grow.trans keep₂.toGrows).T_eq a.ok.toSized (a.bounds v hv).2
    have merge : MergeOk cx sf b (base.live.map .var) := by
      intro q hq
      rw [keep₁.outs _ _ hr] at hq
      cases hq
      refine ⟨co, rs ++ hs, hw', ⟨blk, hblk.trans setblk, ?_⟩, ?_, a.nodup, ?_, ?_, ?_⟩
      · rw [params]
        exact List.map_congr_left fun v hv => by rw [ht v hv]
      · exact (List.map_congr_left ht).trans a.types
      · rw [atomVars_map_var]
        intro v hv hm
        exact Nat.not_le_of_lt (hw₁.kept v (List.mem_append_left _ hm)) (a.bounds v hv).1
      · have len : rs.length = r.tys.length := by simpa using congrArg List.length ar.types
        rw [List.take_left' len]
        rfl
      · rw [← List.append_assoc]
        rfl
    have same : ∀ q, sf.W b.toNat = some q → SameBase q base := by
      intro q hq
      rw [hw'] at hq
      cases hq
      exact ⟨⟨_, rfl⟩, rfl, rfl, rfl⟩
    obtain ⟨impl, blocks₁⟩ := finish sf keep₁ merge same
    obtain ⟨implco, blocks₂⟩ := rec₂ sf keep₂ pend
    refine ⟨impl, fun i q hil he => ?_⟩
    by_cases eq : i = b.toNat
    · subst i
      rw [setcfg] at he
      cases he
      exact ⟨blk, setblk, implco⟩
    by_cases h : i < s₁.blocks.size
    · exact recorded_at blocks₁ same₁ (by omega) h he
    · have hiu := (Array.getElem?_eq_some_iff.mp he).choose
      rw [oku.cfgs] at hiu
      exact recorded_at blocks₂ same₂ (by omega) (by omega) he

theorem p30 : GenMergeGoal := by
  intro hf cx c _ hm ih
  unfold MergeCfg at hm
  split at hm
  · rename_i x arms hc
    exact case_step hf hc ih
  · rename_i as b live0 k hc hk
    exact out_step hf hc hk
  · contradiction

end CoreE.Problems
