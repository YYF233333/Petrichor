/-
Theorem 2, step 5: a value returning to a `case` frame: one block per arm.
-/
module

public import CoreE.Proof.Emit
import all CoreE.Lower

namespace CoreE
open CoreK

private abbrev EArm := String × List EVar × Expr

private abbrev Tags := List (String × List TyId)

variable {cx : LCx} {c : Cfg} {s t : GS} {x : VarId} {arms : List EArm}
  {k : List SFrame} {ps : List VarId} {tys : List TyId} {tags : Tags} {ty : TyId} {whole : Bool}

private theorem gam_mem {gam : Array (Option Atom)} {ks : List VarId} {xs : List EVar} {v : VarId}
    (hm : v ∈ atomVars ((bindG (forget gam ks) xs (ps.map .var)).toList.filterMap id)) :
    v ∈ atomVars (gam.toList.filterMap id) ∨ v ∈ ps := by
  simp only [mem_atomVars, List.mem_filterMap, id_eq, exists_eq_right, Array.mem_toList_iff] at hm ⊢
  rcases (mem_bindG hm).imp_right (by simpa using ·) with h | h
  · left
    rw [forget, Array.mem_map] at h
    obtain ⟨a, ha, he⟩ := h
    split at he
    · split at he
      · contradiction
      · cases he; exact ha
    · rw [← he]; exact ha
  · exact .inr h

private theorem refine_ok {held : List (Nat × VarId)} (hz : ps.Nodup) (x : VarId) (hn : (held.map (·.2)).Nodup)
    (hf : ∀ p ∈ ps, p ∉ held.map (·.2)) :
    ((refineS held x ps).map (·.2)).Nodup ∧
    ∀ v ∈ (refineS held x ps).map (·.2), v ∈ held.map (·.2) ∨ (v ∈ ps ∧ x ∈ held.map (·.2)) := by
  induction held with
  | nil => simp [refineS]
  | cons a held ih =>
    obtain ⟨out, hn⟩ := List.nodup_cons.mp (by simpa only [List.map_cons] using hn)
    obtain ⟨nodup, mem⟩ := ih hn fun p hp h => hf p hp (List.mem_cons_of_mem _ h)
    have step : (refineS (a :: held) x ps).map (·.2) =
        (if a.2 == x then ps else [a.2]) ++ (refineS held x ps).map (·.2) := by
      simp only [refineS, List.flatMap_cons, List.map_append]
      split <;> simp [Function.comp_def]
    rw [step, List.nodup_append]
    by_cases e : a.2 = x
    · simp only [e, beq_self_eq_true, ite_true]
      refine ⟨⟨hz, nodup, ?_⟩, ?_⟩
      · rintro v hv _ hw rfl
        rcases mem v hw with h | h
        · exact hf v hv (List.mem_cons_of_mem _ h)
        · exact out (e ▸ h.2)
      · intro v hv
        rcases List.mem_append.mp hv with h | h
        · exact .inr ⟨h, by simp [e]⟩
        · exact (mem v h).imp (List.mem_cons_of_mem _) fun h => ⟨h.1, List.mem_cons_of_mem _ h.2⟩
    · simp only [beq_false_of_ne e, Bool.false_eq_true, ite_false]
      refine ⟨⟨by simp, nodup, ?_⟩, ?_⟩
      · intro v hv w hw eq
        obtain rfl := List.mem_singleton.mp hv
        subst eq
        rcases mem _ hw with h | h
        · exact out h
        · exact hf _ h.1 (List.mem_cons_self ..)
      · intro v hv
        rcases List.mem_append.mp hv with h | h
        · exact .inl (List.mem_singleton.mp h ▸ List.mem_cons_self ..)
        · exact (mem v h).imp (List.mem_cons_of_mem _) fun h => ⟨h.1, List.mem_cons_of_mem _ h.2⟩

private theorem arm_held {whole : Bool} (hw : WF c s) (fresh : ∀ v ∈ ps, v ∉ c.live) (nd : ps.Nodup) :
    let held := if whole then refineS c.held x (cx.sig.ownArgs ps tys) else c.held
    (held.map (·.2)).Nodup ∧ ∀ v ∈ held.map (·.2), v ∈ c.held.map (·.2) ∨ v ∈ ps := by
  cases whole with
  | false => exact ⟨hw.held, fun _ h => .inl h⟩
  | true =>
    obtain ⟨h1, h2⟩ := refine_ok (nd.sublist (ownArgs_sublist (p := cx.sig) ps tys)) x hw.held
      fun p hp h => fresh p (ownArgs_mem hp) (mem_live_held h)
    exact ⟨h1, fun v hv => (h2 v hv).imp_right fun h => ownArgs_mem h.1⟩

private theorem arm_wf {whole : Bool} {tag : String} {xs : List EVar} {body : Expr} (hw : WF c s)
    (hk : c.sk = .case arms :: k) {ob : Opened} (hp : Opens s t ob tys) :
    WF (armCfg cx c x ty whole tag tys xs body k ob.payload) t := by
  have hw' := hp.grows.wf hw
  obtain ⟨nodup, mem⟩ := arm_held (cx := cx) (x := x) (tys := tys) (whole := whole) hw (hp.not_live hw) hp.nodup
  refine ⟨?_, hw'.joins, nodup, ?_⟩
  · intro v hv
    have fresh_bound (h : v ∈ ob.payload) := (hp.bounds v h).2
    simp only [Cfg.kept, Cfg.live, List.mem_append, List.mem_eraseDups, armCfg, SCtl.vars,
      List.not_mem_nil, or_false] at hv
    apply Or.elim (b := v ∈ ob.payload) _ (fun h => hw'.kept v h) fresh_bound
    simp only [Cfg.kept, Cfg.live, List.mem_append, List.mem_eraseDups, hk,
      List.flatMap_cons, SFrame.vars, List.nil_append]
    rcases hv with ((((hg | hh) | hj) | hs) | ha)
    · rcases gam_mem hg with h | h <;> simp only [h, true_or, or_true]
    · rcases mem v hh with h | h <;> simp only [h, true_or, or_true]
    · simp only [hj, true_or, or_true]
    · simp only [hs, true_or, or_true]
    · simp only [ha, or_true, true_or]
  · intro b live h
    exact hw'.outs b live (hk.symm ▸ List.mem_cons_of_mem _ h)

/-- What one arm or a sequence of arms produces, starting at `s`. The
first arm of the case starts at `base`. -/
private structure ArmsOk (cx : LCx) (c : Cfg) (base s t : GS) (P : GS → Prop) : Prop where
  ok : t.Ok
  grows : Grows s t
  same : Same base.blocks.size s.blocks.size s t
  result : ∀ sf, Keep s t sf → Pend cx c sf → P sf ∧ Recorded cx s.blocks.size t sf

private def ArmSpec (cx : LCx) (c : Cfg) (x : VarId) (ty : TyId) (whole : Bool) (k : List SFrame) (tags : Tags)
    (arm : Arm) (a : EArm) (sf : GS) : Prop :=
  ∃ parts tys, tags.lookup a.1 = some parts ∧ tys = (if whole then parts else parts.map cx.sig.lentTy) ∧
    a.2.1.length = tys.length ∧
    ArmTo (sf.entry cx) sf.T sf.W c.live arm a.1 tys (armCfg cx c x ty whole a.1 tys a.2.1 a.2.2 k)

private theorem arm_lookup {tag : String} (hm : tags.any (·.1 == tag)) :
    tags.lookup tag = some ((tags.lookup tag).getD []) := by
  cases h : tags.lookup tag with
  | some _ => rfl
  | none =>
    obtain ⟨tt, hm, e⟩ := List.any_eq_true.mp hm
    have ne := List.lookup_eq_none_iff.mp h tt hm
    rw [beq_iff_eq.mp e] at ne
    simp at ne

/-- The function mapped over the arms in `gen`, with the membership proof
removed. `case_gen` checks the equality on each attached arm by reduction. -/
private def genArm (cx : LCx) (c : Cfg) (x : VarId) (ty : TyId) (whole : Bool) (k : List SFrame) (tags : Tags)
    (a : EArm) : GenM Arm := do
  let parts := (tags.lookup a.1).getD []
  let tys := if whole then parts else parts.map cx.sig.lentTy
  need (!tys.contains noRef) "case: the borrow of a part is not declared"
  need (a.2.1.length == tys.length) "case arm binds another number of values"
  let ob ← openBlock cx a.1 (armOpen cx c x ty whole a.1 k) tys
  let ob := { ob with borrows := armBorrows cx c x tys ob.payload }
  let cb := armCfg cx c x ty whole a.1 tys a.2.1 a.2.2 k ob.payload
  fill ob cb (← gen cx cb)
  let zs ← tys.mapM (fresh "c")
  return { tag := a.1, binds := zs.toArray, target := { block := ob.block, args := (zs.map Atom.var).toArray } }

private theorem arm_lt {a : EArm} (hc : c.ctl = .ret [.var x]) (hk : c.sk = .case arms :: k)
    (hm : a ∈ arms) : GenLt cx (armCfg cx c x ty whole a.1 tys a.2.1 a.2.2 k ps) c := by
  apply Prod.Lex.left
  have := Expr.sz_le_arms hm
  simp only [Cfg.msr, armCfg, hc, hk, SCtl.sz, skSz, SFrame.sz]
  omega

private theorem genArm_ok {base : GS} {a : EArm} {arm : Arm}
    (freshGoal : GenFreshGoal) (ih : ∀ c', GenLt cx c' c → GenOk cx c')
    (hc : c.ctl = .ret [.var x]) (hk : c.sk = .case arms :: k) (hw : WF c base)
    (hm : a ∈ arms) (htag : tags.any (·.1 == a.1)) (hs : s.Ok) (g : Grows base s)
    (h : genArm cx c x ty whole k tags a s = .ok (arm, t)) :
    ArmsOk cx c base s t (ArmSpec cx c x ty whole k tags arm a) := by
  unfold genArm at h
  obtain ⟨_, h⟩ := need_bind_ok h
  obtain ⟨hlen, h⟩ := need_bind_ok h
  obtain ⟨ob₀, opened, hopen, h⟩ := bind_ok h
  let tys := if whole then (tags.lookup a.1).getD [] else ((tags.lookup a.1).getD []).map cx.sig.lentTy
  let ob : Opened := { ob₀ with
    borrows := armBorrows cx c x tys ob₀.payload }
  obtain ⟨⟨ss, ed⟩, generated, hgen, h⟩ := bind_ok h
  obtain ⟨⟨⟩, filled, hfill, h⟩ := bind_ok h
  obtain ⟨zs, out, hfresh, h⟩ := bind_ok h
  obtain ⟨rfl, hout⟩ := pure_ok h
  subst out
  let cb := armCfg cx c x ty whole a.1 tys a.2.1 a.2.2 k ob.payload
  change fill ob cb _ _ = _ at hfill
  change gen cx cb opened = .ok ((ss, ed), generated) at hgen
  have op : Opens s opened ob tys := (open_new hs hopen).lends _
  have wf := g.wf hw
  have wfb : WF cb opened := arm_wf wf hk op
  obtain ⟨genOk, post⟩ := ih cb (arm_lt hc hk hm) opened ss ed generated op.ok wfb trivial hgen
  obtain ⟨reach, above⟩ := freshGoal.above op.ok.toSized hgen
  have genSame : Same base.blocks.size opened.blocks.size opened generated :=
    above fun b live hm => (hw.outs b live (hk.symm ▸ List.mem_cons_of_mem _ hm)).1
  have f := fill_fills genOk (Nat.lt_of_lt_of_le op.lt reach.blocks) hfill
  have vars := fresh_types f.ok hfresh
  have grow := (op.grows.trans reach.toGrows).trans f.grows
  have tail := f.grows.trans vars.grows
  refine ⟨vars.ok, grow.trans vars.grows, ?_, ?_⟩
  · exact ((op.same _).trans (genSame.mono (Nat.le_refl _) op.grows.blocks)).trans
      ((f.before op.id).trans (vars.same _ _))
  intro sf keep pend
  have inner := keep.inner tail ((f.after op.lt).trans (vars.same _ _)) op.grows.blocks tail.blocks
  have pend' : Pend cx cb sf := fun b live hm => pend b live (hk.symm ▸ List.mem_cons_of_mem _ hm)
  obtain ⟨impl, recs⟩ := post sf inner pend'
  have toFinal := reach.toGrows.trans inner.toGrows
  have saved := (vars.same _ _).trans keep.same
  have atBlock := saved ob.block.toNat (Nat.le_of_eq op.id.symm) (by rw [vars.size]; exact f.ok.cfg_lt f.cfg)
  refine ⟨⟨_, tys, arm_lookup htag, rfl, beq_iff_eq.mp hlen, zs, ob.payload, rfl, List.toList_toArray,
    List.toList_toArray, vars.length, op.length, op.typed toFinal,
    vars.not_live (grow.wf wf), op.not_live wf, vars.nodup, op.nodup,
    f.target atBlock (op.params_in toFinal)⟩, ?_⟩
  unfold Recorded
  rw [vars.blocks, vars.cfgs]
  exact f.recorded op.id op.size impl recs

private theorem arms_ok {base : GS} {as : List EArm} {aks : List Arm}
    (freshGoal : GenFreshGoal) (ih : ∀ c', GenLt cx c' c → GenOk cx c')
    (hc : c.ctl = .ret [.var x]) (hk : c.sk = .case arms :: k) (hw : WF c base)
    (htags : ∀ a ∈ arms, tags.any (·.1 == a.1)) (sub : as ⊆ arms) (hs : s.Ok) (g : Grows base s)
    (h : as.mapM (genArm cx c x ty whole k tags) s = .ok (aks, t)) :
    aks.length = as.length ∧ ArmsOk cx c base s t
      (fun sf => ∀ aa ∈ aks.zip as, ArmSpec cx c x ty whole k tags aa.1 aa.2 sf) := by
  induction as generalizing s aks with
  | nil =>
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨rfl, hs, grows_refl _, same_refl _ _ _, fun _ _ _ => ⟨by simp, hs.no_records⟩⟩
  | cons a as tail =>
    rw [List.mapM_cons] at h
    obtain ⟨arm, r, ha, h⟩ := bind_ok h
    obtain ⟨rest, _, hr, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    have hm := sub (List.mem_cons_self ..)
    have head := genArm_ok freshGoal ih hc hk hw hm (htags a hm) hs g ha
    obtain ⟨len, more⟩ := tail (fun _ h => sub (List.mem_cons_of_mem _ h)) head.ok (g.trans head.grows) hr
    have saved := more.same.mono g.blocks (Nat.le_refl _)
    refine ⟨by simp [len], more.ok, head.grows.trans more.grows,
      head.same.trans (more.same.mono (Nat.le_refl _) head.grows.blocks), ?_⟩
    intro sf keep pend
    obtain ⟨ha', hs'⟩ := head.result sf
      (keep.inner more.grows saved (Nat.le_refl _) more.grows.blocks) pend
    obtain ⟨hr', ht'⟩ := more.result sf
      ⟨keep.toGrows, keep.same.mono head.grows.blocks (Nat.le_refl _)⟩ pend
    refine ⟨?_, hs'.append saved ht'⟩
    intro aa hm'
    rw [List.zip_cons_cons] at hm'
    rcases List.mem_cons.mp hm' with rfl | hm'
    · exact ha'
    · exact hr' aa hm'

private theorem map_attached {f : {a // a ∈ arms} → GenM Arm} {g : EArm → GenM Arm} {aks : List Arm}
    (h : arms.attach.mapM f s = .ok (aks, t)) (eq : ∀ a ha, f ⟨a, ha⟩ = g a) :
    arms.mapM g s = .ok (aks, t) := by
  rw [List.mapM_subtype eq, List.unattach_attach] at h
  exact h

private theorem case_gen {as : List Atom} {ss : List Stmt} {ed : Edge}
    (hc : c.ctl = .ret as) (hk : c.sk = .case arms :: k)
    (h : gen cx c s = .ok ((ss, ed), t)) :
    ∃ x ty whole tags aks, as = [.var x] ∧ caseArms cx.sig (s.T x) = some (ty, whole, tags) ∧
      (cx.sig.kindOf (s.T x) = .ctx → heldVar c.held (.var x) = false) ∧
      (whole = true → cx.sig.owns (s.T x) = true → heldVar c.held (.var x) = true) ∧
      (∀ tt ∈ tags, (arms.filter (·.1 == tt.1)).length = 1) ∧
      (∀ a ∈ arms, tags.any (·.1 == a.1)) ∧
      arms.mapM (genArm cx c x ty whole k tags) s = .ok (aks, t) ∧
      ss = [] ∧ ed = .case (.var x) aks.toArray := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar, loans⟩
  change ctl = _ at hc
  change sk = _ at hk
  subst ctl sk
  rw [gen.eq_def] at h
  rcases as with _ | ⟨(x | _), _ | ⟨_, _⟩⟩ <;> try contradiction
  obtain ⟨xt, r, hty, step⟩ := bind_ok h
  clear h
  change Except.ok (ε := String) (s.T x, s) = .ok (xt, r) at hty
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hty)
  dsimp only at step
  cases hca : caseArms cx.sig (s.T x) with
  | none => rw [hca] at step; contradiction
  | some o =>
  obtain ⟨ty, whole, tags⟩ := o
  simp only [hca] at step
  obtain ⟨hnh, step⟩ := need_bind_ok step
  obtain ⟨has, step⟩ := need_bind_ok step
  obtain ⟨first, step⟩ := need_bind_ok step
  obtain ⟨second, step⟩ := need_bind_ok step
  obtain ⟨aks, _, run, done⟩ := bind_ok step
  obtain ⟨eq, rfl⟩ := pure_ok done
  rcases Prod.mk.inj eq with ⟨rfl, rfl⟩
  refine ⟨x, ty, whole, tags, aks, rfl, hca, ?_, ?_, ?_, ?_, map_attached run ?_, rfl, rfl⟩
  · intro hkctx
    simp [hkctx] at hnh
    exact hnh
  · intro whole owns; simpa [whole, owns] using has
  · rintro ⟨tag, ts⟩ hm
    exact beq_iff_eq.mp (List.all_eq_true.mp first _ hm)
  · rintro ⟨tag, xs, body⟩ hm
    exact List.all_eq_true.mp second _ hm
  · rintro ⟨tag, xs, body⟩ hm
    rfl

public theorem genOk_case_pop : GenStep CasePopCfg := by
  intro cx c _ cfg ih s ss ed t hs hw _ h
  unfold CasePopCfg at cfg
  split at cfg <;> try contradiction
  rename_i as arms k hc hk
  obtain ⟨x, ty, whole, tags, aks, rfl, hca, hnh, has, cover, valid, run, rfl, rfl⟩ := case_gen hc hk h
  obtain ⟨len, out⟩ := arms_ok gen_fresh ih hc hk hw valid (List.Subset.refl _) hs (grows_refl _) run
  refine ⟨out.ok, ?_⟩
  intro sf keep pend
  obtain ⟨spec, recs⟩ := out.result sf keep pend
  have heq : sf.T x = s.T x :=
    (out.grows.trans keep.toGrows).T_eq hs.toSized (hw.kept x (List.mem_append_left _ (by
      rw [Cfg.live, List.mem_eraseDups, hc]
      exact List.mem_append_right _ (mem_atomVars.mpr (List.mem_cons_self ..)))))
  refine ⟨Impl.case hc hk (by rwa [heq]) (by rwa [heq]) (by rwa [heq]) cover valid len spec, recs⟩

end CoreE
