/-
Theorem 2, step 5: a `case` expression, which reserves its merge block and
makes it from the record its paths fix, and a value falling through to a
merge.
-/
module

public import CoreE.Proof.Emit
import all CoreE.Lower

public section

namespace CoreE
open CoreK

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
    let live := outLive (fun v => cx.sig.owns (s.T v) || (c.loans.lostAt b).contains v) c.held live0
    let args := outArgs c.held live as
    ∃ holds, holdPositions c.held live args = some holds ∧
      ss = [] ∧ ed = .jump { block := b, args := args.toArray } ∧
      let r : OutRec := ⟨atomVars live, as.map (atomType cx s), (hiddenOf c.held live as).map s.T, holds⟩
      s'.outs[b.toNat]? = some (some r) ∧
      (s' = s ∨ s' = { s with outs := s.outs.setIfInBounds b.toNat (some r) }) := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  simp only at hc hk; subst hc hk
  rw [gen.eq_def] at hg
  obtain ⟨-, hg⟩ := need_bind_ok hg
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
      simp [hb, GS.T, hiddenOf]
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
  let keep := fun v => !(cx.sig.owns (s.T v) || (c.loans.lostAt b).contains v) || c.held.any (·.2 == v)
  let live := outLive (fun v => cx.sig.owns (s.T v) || (c.loans.lostAt b).contains v) c.held (vs.map .var)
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
      simpa [Array.getElem?_setIfInBounds, h] using hi
  · have hgrows := reach.toGrows.trans hkeep.toGrows
    have ht (v : VarId) (hm : v ∈ vs) := hgrows.T_eq hok.toSized (hvs v hm)
    have hlive : live = outLive (fun v => cx.sig.owns (sf.T v) || (c.loans.lostAt b).contains v) c.held (vs.map .var) := by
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

private def scrutinee (cx : LCx) (c : Cfg) (x : Expr) (arms : List (String × List EVar × Expr)) (b : BlockId) : Cfg :=
  { c with ctl := .eval x, sk := [.case arms, .out b ((caseBase c x).live.map .var)], loans := c.toMeet cx (.case x arms) b }

private def resume (base : Cfg) (r : OutRec) (rs hs : List VarId) (l : Loans) : Cfg :=
  { base with ctl := .ret (rs.map .var), held := mergeHeld r (r.uses ++ rs ++ hs),
              gam := forget base.gam (base.live.filter (!r.uses.contains ·)), runCtx := none, loans := l }

private theorem case_run {cx : LCx} {c : Cfg} {x : Expr} {arms : List (String × List EVar × Expr)}
    {s s' : GS} {ss : List Stmt} {ed : Edge}
    (hc : c.ctl = .eval (.case x arms)) (hg : gen cx c s = .ok ((ss, ed), s')) :
    ∃ b s₀ s₁, reserve "out" s = .ok (b, s₀) ∧
      gen cx (scrutinee cx c x arms b) s₀ = .ok ((ss, ed), s₁) ∧
      (s₁.outs[b.toNat]?.join = none ∧ s' = s₁ ∨
       ∃ r : OutRec, ∃ rs sr hs sp t code,
        s₁.outs[b.toNat]? = some (some r) ∧
        r.tys.mapM (fresh "r") s₁ = .ok (rs, sr) ∧ r.hide.mapM (fresh "h") sr = .ok (hs, sp) ∧
        let co := resume (caseBase c x) r rs hs ((caseBase c x).loans.met (c.toMeet cx (.case x arms) b) b)
        gen cx co sp = .ok (code, t) ∧
        fill ⟨b, r.uses, (rs ++ hs).map (fun v => (v, sp.T v)), rs ++ hs, [], []⟩ co code t = .ok ((), s')) := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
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
    obtain ⟨rfl, code, t, hco, hf⟩ := typed_fill h₅
    exact ⟨b, s₀, s₁, hb, hx, .inr ⟨r, rs, sr, hs, sp, t, code, Option.join_eq_some_iff.mp hr,
      hrs, hhs, hco, hf⟩⟩

private theorem wf_ret {s : GS} {c : Cfg} (hw : WF c s) (ks rs : List VarId)
    (held : List (Nat × VarId)) (nd : (held.map (·.2)).Nodup)
    (hh : ∀ v ∈ held.map (·.2), v.toNat < s.names.size)
    (hr : ∀ v ∈ rs, v.toNat < s.names.size) (runCtx : Option VarId := c.runCtx) (loans : Loans := c.loans) :
    WF { c with gam := forget c.gam ks, ctl := .ret (rs.map .var), held, runCtx, loans } s := by
  refine ⟨fun v hv => ?_, hw.joins, nd, hw.outs⟩
  have h := hw.kept v
  simp only [Cfg.kept, Cfg.live, List.mem_eraseDups, List.mem_append, SCtl.vars, atomVars_map_var] at hv h
  grind only [names_forget]

private theorem wf_base {s : GS} {c : Cfg} (hw : WF c s) (x : Expr) : WF (caseBase c x) s := by
  unfold caseBase
  refine wf_ret hw _ [] _ (List.Pairwise.sublist (List.filter_sublist.map _) hw.held) ?_ (by simp)
  intro v hv
  have hm := (List.filter_sublist.map _).subset hv
  apply hw.kept
  simp only [Cfg.kept, Cfg.live, List.mem_eraseDups, List.mem_append, hm, or_true, true_or]

private theorem wf_scrutinee {cx : LCx} {s : GS} {c : Cfg} {x : Expr} {arms : List (String × List EVar × Expr)}
    {b : BlockId} (hw : WF c s) (hb : b.toNat < s.blocks.size) : WF (scrutinee cx c x arms b) s := by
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
    exact ⟨hb, _, rfl, (eraseDups_sublist_nodup _).2⟩

private theorem wf_resume {s sp : GS} {m : Loans} {base : Cfg} {r : OutRec} {rs hs : List VarId}
    (hw : WF base s) (hr : r.Ok s.names.size) (a : NewVars s sp (rs ++ hs) (r.tys ++ r.hide)) :
    WF (resume base r rs hs m) sp := by
  have held := a.merge_held hr
  rw [← List.append_assoc] at held
  exact wf_ret (a.grows.wf hw) _ rs _ held.2 held.1 (fun v hv => (a.bounds v (List.mem_append_left _ hv)).2) none m

private theorem case_step (hf : GenFreshGoal) {cx : LCx} {c : Cfg} {x : Expr}
    {arms : List (String × List EVar × Expr)} (hc : c.ctl = .eval (.case x arms))
    (ih : ∀ c', GenLt cx c' c → GenOk cx c') : GenOk cx c := by
  intro s ss ed s' hok hw _ hg
  obtain ⟨b, s₀, s₁, hb, hx, rest⟩ := case_run hc hg
  have nb := reserve_new hok hb
  have lo := nb.grows.blocks
  have hw₀ := wf_scrutinee (cx := cx) (x := x) (arms := arms) (nb.grows.wf hw) nb.lt
  have lt₀ : GenLt cx (scrutinee cx c x arms b) c := by
    simp only [GenLt, Prod.lex_def, scrutinee, Cfg.msr, hc, SCtl.sz, skSz, SFrame.sz, Expr.sz]
    omega
  obtain ⟨ok₁, rec₁⟩ := ih _ lt₀ _ _ _ _ nb.ok hw₀ (by simp [CtlOk, scrutinee]) hx
  have reach := (hf _ _ _ _ _ _ nb.ok.toSized hx).1
  have bound := Nat.lt_of_lt_of_le nb.lt reach.blocks
  let base := caseBase c x
  -- The scrutinee has just one merge frame. Its owner must supply both MergeOk and the base for SStep.case.
  have finish (sf : GS) (keep : Keep s₀ s₁ sf) (merge : MergeOk cx sf b (base.live.map .var))
      (same : ∀ co, sf.W b.toNat = some co → SameBase co base) :
      Impl cx (sf.entry cx) sf.T sf.W c ss ed ∧ Recorded cx s₀.blocks.size s₁ sf := by
    have pend : Pend cx (scrutinee cx c x arms b) sf := by
      intro ob l hm
      simp [scrutinee] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact merge
    obtain ⟨impl, blocks⟩ := rec₁ sf keep pend
    exact ⟨.silent (.case hc rfl same) impl, blocks⟩
  rcases rest with ⟨noneSet, rfl⟩ | ⟨r, rs, sr, hs, sp, t, code, hr, hrs, hhs, hco, hfill⟩
  · refine ⟨ok₁, fun sf hk _ => ?_⟩
    have noCfg := nb.empty_in reach
    obtain ⟨_, hc', ho'⟩ := hk.same b.toNat (Nat.le_of_eq nb.id.symm) bound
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
    · rw [nb.size]; rw [nb.id] at eq; omega
  · let co := resume base r rs hs (base.loans.met (c.toMeet cx (.case x arms) b) b)
    have ar := fresh_types ok₁ hrs
    have a := ar.append (fresh_types ar.ok hhs)
    have g := nb.grows.trans reach.toGrows
    have hw₁ : WF base s₁ := g.wf (wf_base hw x)
    have hwco : WF co sp := wf_resume hw₁ (ok₁.recs _ _ hr) a
    have ltco : GenLt cx co c := by
      simp only [GenLt, Prod.lex_def, co, resume, base, caseBase, Cfg.msr, hc, SCtl.sz, Expr.sz]
      omega
    obtain ⟨okt, rec₂⟩ := ih _ ltco _ _ _ _ a.ok hwco (by simp [CtlOk, co, resume]) hco
    obtain ⟨call, above⟩ := hf.above a.ok.toSized hco
    have same := above (lo := s₀.blocks.size) (fun ob l hm => Nat.lt_of_lt_of_le (hw.outs ob l hm).1 lo)
    have body := a.grows.trans call.toGrows
    have bt := Nat.lt_of_lt_of_le bound body.blocks
    have f := fill_fills okt bt hfill
    -- The reservation precedes both calls, so filling it leaves both ranges intact.
    have same₁ := (a.same _ _).trans (same.mono (Nat.le_refl _) a.grows.blocks)
    have tail := body.trans f.grows
    have old := (f.after nb.lt).mono (Nat.le_refl _) body.blocks
    have b₂ := Nat.lt_of_lt_of_le bound a.grows.blocks
    refine ⟨f.ok, fun sf hk pend => ?_⟩
    have keep₁ := hk.inner tail (same₁.trans old) lo tail.blocks
    have keep₂ := hk.inner f.grows (f.after b₂) (g.trans a.grows).blocks f.grows.blocks
    have kept := hk.same b.toNat (Nat.le_of_eq nb.id.symm) (f.ok.cfg_lt f.cfg)
    have final := call.toGrows.trans keep₂.toGrows
    obtain ⟨params, hw'⟩ := f.target (cx := cx) kept
      (final.params_eq a.ok.toSized fun v hv => (a.bounds v hv).2)
    have merge : MergeOk cx sf b (base.live.map .var) := by
      intro q hq
      rw [keep₁.outs _ _ hr] at hq
      cases hq
      refine ⟨co, rs ++ hs, hw', params, a.types_in final, a.nodup, ?_, ?_, ?_⟩
      · rw [atomVars_map_var]
        exact a.not_live hw₁
      · rw [List.take_left' ar.length]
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
    rw [a.size] at blocks₂
    exact ⟨impl, f.recorded nb.id nb.size implco (blocks₁.append same₁ blocks₂)⟩

theorem genOk_merge : GenStep MergeCfg := by
  intro cx c _ hm ih
  unfold MergeCfg at hm
  split at hm
  · rename_i x arms hc
    exact case_step gen_fresh hc ih
  · rename_i as b live0 k hc hk
    exact out_step gen_fresh hc hk
  · contradiction

end CoreE
