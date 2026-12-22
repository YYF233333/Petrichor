/-
Theorem 2, step 5: a value returning to a `case` frame: one block per arm.
-/
import CoreE.Proof.Emit

namespace CoreE
open CoreK

private abbrev EArm := String × List EVar × Expr

private abbrev Tags := List (String × List TyId)

variable {cx : LCx} {c : Cfg} {s t : GS} {x : VarId} {arms : List EArm}
  {k : List SFrame} {ps : List VarId} {tys : List TyId} {tags : Tags}

/-- A name read after the arm binders came from the old environment or the payload. -/
private theorem bind_mem {gam : Array (Option Atom)} {xs : List EVar} {v : VarId}
    (hm : some (Atom.var v) ∈ bindG gam xs (ps.map .var)) :
    some (Atom.var v) ∈ gam ∨ v ∈ ps := by
  induction xs generalizing gam ps with
  | nil => exact .inl hm
  | cons y ys ih =>
    cases ps with
    | nil => exact .inl hm
    | cons z zs =>
      rw [List.map_cons, bindG] at hm
      rcases ih hm with h | h
      · obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp h
        rw [Array.getElem?_setIfInBounds] at hi
        split at hi
        · split at hi
          · cases hi
            exact .inr (List.mem_cons_self ..)
          · contradiction
        · exact .inl (Array.mem_of_getElem? hi)
      · exact .inr (List.mem_cons_of_mem _ h)

private theorem gam_mem {gam : Array (Option Atom)} {ks : List VarId} {xs : List EVar} {v : VarId}
    (hm : v ∈ atomVars ((bindG (forget gam ks) xs (ps.map .var)).toList.filterMap id)) :
    v ∈ atomVars (gam.toList.filterMap id) ∨ v ∈ ps := by
  simp only [mem_atomVars, List.mem_filterMap, id_eq, exists_eq_right, Array.mem_toList_iff] at hm ⊢
  rcases bind_mem hm with h | h
  · left
    rw [forget, Array.mem_map] at h
    obtain ⟨a, ha, he⟩ := h
    split at he
    · split at he
      · contradiction
      · cases he; exact ha
    · rw [← he]; exact ha
  · exact .inr h

private theorem refine_ok {held : List (Nat × VarId)} (hn : (held.map (·.2)).Nodup)
    (hf : ∀ p ∈ ps, p ∉ held.map (·.2)) (x : VarId) :
    ((refineS held x ps).map (·.2)).Nodup ∧
    ∀ v ∈ (refineS held x ps).map (·.2), v ∈ held.map (·.2) ∨ v ∈ ps := by
  unfold refineS
  split
  · rename_i z
    rw [List.map_map]
    constructor
    · rw [List.Nodup, List.pairwise_map] at hn ⊢
      apply hn.imp_of_mem
      intro a b ha hb ne
      have hz := hf z (List.mem_cons_self ..)
      have hza : a.2 ≠ z := fun e => hz (List.mem_map.mpr ⟨a, ha, e⟩)
      have hzb : b.2 ≠ z := fun e => hz (List.mem_map.mpr ⟨b, hb, e⟩)
      simp only [Function.comp_apply, beq_iff_eq]
      split <;> split
      · rename_i ha' hb'
        exact False.elim (ne (ha'.trans hb'.symm))
      · exact Ne.symm hzb
      · exact hza
      · exact ne
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      simp only [Function.comp_apply]
      split
      · exact .inr (List.mem_cons_self ..)
      · exact .inl (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · exact ⟨hn.sublist (List.filter_sublist.map _),
      fun _ hv => .inl ((List.filter_sublist.map _).subset hv)⟩

private theorem arm_wf {xs : List EVar} {body : Expr} (hw : WF c s) (hk : c.sk = .case arms :: k)
    {ob : Opened} (hp : Opens s t ob tys) : WF (armCfg c x xs body k ob.payload) t := by
  have hw' := hp.grows.wf hw
  obtain ⟨nodup, mem⟩ := refine_ok hw.held
    (fun p hm h => hp.not_live hw p hm (mem_live_held h)) x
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

private def ArmSpec (cx : LCx) (c : Cfg) (x : VarId) (k : List SFrame) (tags : Tags)
    (arm : Arm) (a : EArm) (sf : GS) : Prop :=
  ∃ tys, tags.lookup a.1 = some tys ∧ a.2.1.length = tys.length ∧
    ArmTo (sf.entry cx) sf.T sf.W c.live arm a.1 tys (armCfg c x a.2.1 a.2.2 k)

private theorem arm_lookup {tag : String} (hm : tags.any (·.1 == tag)) :
    tags.lookup tag = some (((tags.find? (·.1 == tag)).map (·.2)).getD []) := by
  induction tags with
  | nil => contradiction
  | cons p ts ih =>
    obtain ⟨t, ts'⟩ := p
    by_cases eq : t = tag
    · subst t
      simp
    · rw [List.any_cons, beq_eq_false_iff_ne.mpr eq, Bool.false_or] at hm
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm eq)]
      simpa [eq] using ih hm

/-- The function mapped over the arms in `gen`, with the membership proof
removed. `case_gen` checks the equality on each attached arm by reduction. -/
private def genArm (cx : LCx) (c : Cfg) (x : VarId) (k : List SFrame) (tags : Tags)
    (a : EArm) : GenM Arm := do
  let tys := ((tags.find? (·.1 == a.1)).map (·.2)).getD []
  need (a.2.1.length == tys.length) "case arm binds another number of values"
  let ob ← openBlock cx a.1 { c with ctl := .ret [], sk := k, gam := forget c.gam (movedVars c.held [.var x]),
                                     held := c.held.filter (·.2 != x) } tys
  let cb := armCfg c x a.2.1 a.2.2 k ob.payload
  fill ob cb (← gen cx cb)
  let zs ← tys.mapM (fresh "c")
  return { tag := a.1, binds := zs.toArray, target := { block := ob.block, args := (zs.map Atom.var).toArray } }

private theorem arm_lt {a : EArm} (hc : c.ctl = .ret [.var x]) (hk : c.sk = .case arms :: k)
    (hm : a ∈ arms) : GenLt cx (armCfg c x a.2.1 a.2.2 k ps) c := by
  apply Prod.Lex.left
  have := Expr.sz_le_arms hm
  simp only [Cfg.msr, armCfg, hc, hk, SCtl.sz, skSz, SFrame.sz]
  omega

private theorem genArm_ok {base : GS} {a : EArm} {arm : Arm}
    (freshGoal : GenFreshGoal) (ih : ∀ c', GenLt cx c' c → GenOk cx c')
    (hc : c.ctl = .ret [.var x]) (hk : c.sk = .case arms :: k) (hw : WF c base)
    (hm : a ∈ arms) (htag : tags.any (·.1 == a.1)) (hs : s.Ok) (g : Grows base s)
    (h : genArm cx c x k tags a s = .ok (arm, t)) :
    ArmsOk cx c base s t (ArmSpec cx c x k tags arm a) := by
  unfold genArm at h
  obtain ⟨hlen, h⟩ := need_bind_ok h
  obtain ⟨ob, opened, hopen, h⟩ := bind_ok h
  obtain ⟨⟨ss, ed⟩, generated, hgen, h⟩ := bind_ok h
  obtain ⟨⟨⟩, filled, hfill, h⟩ := bind_ok h
  obtain ⟨zs, out, hfresh, h⟩ := bind_ok h
  obtain ⟨rfl, hout⟩ := pure_ok h
  subst out
  let cb := armCfg c x a.2.1 a.2.2 k ob.payload
  change gen cx cb opened = .ok ((ss, ed), generated) at hgen
  have op := open_new hs hopen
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
  refine ⟨⟨_, arm_lookup htag, beq_iff_eq.mp hlen, zs, ob.payload, rfl, List.toList_toArray,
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
    (h : as.mapM (genArm cx c x k tags) s = .ok (aks, t)) :
    aks.length = as.length ∧ ArmsOk cx c base s t
      (fun sf => ∀ aa ∈ aks.zip as, ArmSpec cx c x k tags aa.1 aa.2 sf) := by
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
    ∃ x tags aks, as = [.var x] ∧ caseTags cx.sig (s.T x) = some tags ∧
      (∀ tt ∈ tags, (arms.filter (·.1 == tt.1)).length = 1) ∧
      (∀ a ∈ arms, tags.any (·.1 == a.1)) ∧
      arms.mapM (genArm cx c x k tags) s = .ok (aks, t) ∧
      ss = [] ∧ ed = .case (.var x) aks.toArray := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  change ctl = _ at hc
  change sk = _ at hk
  subst ctl sk
  rw [gen.eq_def] at h
  rcases as with _ | ⟨(x | _), _ | ⟨_, _⟩⟩ <;> try contradiction
  obtain ⟨ty, r, hty, gen'⟩ := bind_ok h
  clear h
  change Except.ok (ε := String) (s.T x, s) = .ok (ty, r) at hty
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hty)
  refine ⟨x, ?_⟩
  unfold caseTags
  split at gen' <;> try contradiction
  all_goals
    rename_i kind
    rw [kind]
    obtain ⟨tags, r, ht, step⟩ := bind_ok gen'
    clear gen'
    obtain ⟨rfl, rfl⟩ := pure_ok ht
    obtain ⟨first, step⟩ := need_bind_ok step
    obtain ⟨second, step⟩ := need_bind_ok step
    obtain ⟨aks, _, run, done⟩ := bind_ok step
    obtain ⟨eq, rfl⟩ := pure_ok done
    rcases Prod.mk.inj eq with ⟨rfl, rfl⟩
    refine ⟨_, aks, rfl, rfl, ?_, ?_, map_attached run ?_, rfl, rfl⟩
    · rintro ⟨tag, ts⟩ hm
      exact beq_iff_eq.mp (List.all_eq_true.mp first _ hm)
    · rintro ⟨tag, xs, body⟩ hm
      exact List.all_eq_true.mp second _ hm
    · rintro ⟨tag, xs, body⟩ hm
      rfl

theorem genOk_case_pop : GenStep CasePopCfg := by
  intro cx c _ cfg ih s ss ed t hs hw _ h
  unfold CasePopCfg at cfg
  split at cfg <;> try contradiction
  rename_i as arms k hc hk
  obtain ⟨x, tags, aks, rfl, htags, cover, valid, run, rfl, rfl⟩ := case_gen hc hk h
  obtain ⟨len, out⟩ := arms_ok gen_fresh ih hc hk hw valid (List.Subset.refl _) hs (grows_refl _) run
  refine ⟨out.ok, ?_⟩
  intro sf keep pend
  obtain ⟨spec, recs⟩ := out.result sf keep pend
  refine ⟨Impl.case hc hk ?_ cover valid len spec, recs⟩
  have hx : x ∈ c.live := by
    rw [Cfg.live, List.mem_eraseDups, hc]
    exact List.mem_append_right _ (mem_atomVars.mpr (List.mem_cons_self ..))
  rw [(out.grows.trans keep.toGrows).T_eq hs.toSized (hw.kept x (List.mem_append_left _ hx))]
  exact htags

end CoreE
