import Problems.Goals

namespace CoreE.Problems
open CoreK

variable {cx : LCx} {c : Cfg} {s t : GS} {as : List Atom} {h : Label} {j : JInfo}
  {rest : List (Nat × VarId)}

private theorem bind_ok {α β : Type} {x : GenM α} {f : α → GenM β} {b : β}
    (he : (x >>= f) s = .ok (b, t)) : ∃ a u, x s = .ok (a, u) ∧ f a u = .ok (b, t) := by
  change (x s >>= fun p => f p.1 p.2) = .ok (b, t) at he
  obtain ⟨⟨a, u⟩, hx, hf⟩ := Except.bind_ok_iff.mp he
  exact ⟨a, u, hx, hf⟩

private theorem need_ok {b : Bool} {msg : String} (he : need b msg s = .ok ((), t)) :
    b = true ∧ t = s := by
  unfold need at he
  split at he
  · cases he
    exact ⟨by assumption, rfl⟩
  · cases he

private theorem loop_ok {α : Type} {xs : List α} {f : α → PUnit → GenM (ForInStep PUnit)}
    {P : α → Prop} (he : forIn xs PUnit.unit f s = .ok (PUnit.unit, t))
    (step : ∀ a r u, f a PUnit.unit s = .ok (r, u) → P a ∧ r = .yield PUnit.unit ∧ u = s) :
    (∀ a ∈ xs, P a) ∧ t = s := by
  induction xs with
  | nil => rw [List.forIn_nil] at he; cases he; simp
  | cons a xs ih =>
    rw [List.forIn_cons] at he
    obtain ⟨r, u, ha, ht⟩ := bind_ok he
    obtain ⟨hp, rfl, rfl⟩ := step a r u ha
    obtain ⟨hps, rfl⟩ := ih ht
    exact ⟨List.forall_mem_cons.mpr ⟨hp, hps⟩, rfl⟩

private theorem needFits_ok {ts : List TyId} {msg : String}
    (he : needFits cx as ts msg s = .ok ((), t)) : VarsTyped s.T as ts ∧ t = s := by
  unfold needFits at he
  obtain ⟨⟨⟩, u, hn, h₁⟩ := bind_ok he
  obtain ⟨hlen, hu⟩ := need_ok hn
  subst u
  obtain ⟨⟨⟩, _, hl, h₂⟩ := bind_ok h₁
  cases h₂
  have hp := loop_ok (P := fun p => ∀ x, p.1 = .var x → s.T x = p.2) hl (by
    rintro ⟨a, ty⟩ r u ha
    obtain ⟨b, _, hf, h₃⟩ := bind_ok ha
    obtain ⟨⟨⟩, _, hn, h₄⟩ := bind_ok h₃
    obtain ⟨hb, rfl⟩ := need_ok hn
    cases h₄
    cases a <;> cases hf
    · exact ⟨fun x hx => by cases hx; exact beq_iff_eq.mp hb, rfl, rfl⟩
    · exact ⟨fun _ hx => (by cases hx), rfl, rfl⟩)
  exact ⟨⟨beq_iff_eq.mp hlen, hp.1⟩, hp.2⟩

private theorem checkJump_ok (he : checkJump cx c h as s = .ok (j, t)) :
    JumpOk s.T c h as j ∧ t = s := by
  unfold checkJump at he
  cases hj : c.joins.find? (·.label == h) with
  | none => rw [hj] at he; cases he
  | some j' =>
    rw [hj] at he
    obtain ⟨⟨⟩, u, hf, h₁⟩ := bind_ok he
    obtain ⟨ht, hu⟩ := needFits_ok hf
    subst u
    obtain ⟨⟨⟩, v, hl, h₂⟩ := bind_ok h₁
    have hp := loop_ok (P := fun p => heldVar c.held p.2 = (p.1 != .none)) hl (by
      rintro ⟨m, a⟩ r u ha
      by_cases hm : (m == KHold.none) = true <;> simp only [hm, ↓reduceIte] at ha
      all_goals
        obtain ⟨⟨⟩, _, hn, hr⟩ := bind_ok ha
        obtain ⟨hb, rfl⟩ := need_ok hn
        cases hr
        exact ⟨by simpa only [bne, hm, Bool.not_true, Bool.not_eq_true', Bool.not_false] using hb,
          rfl, rfl⟩)
    obtain ⟨hm, hv⟩ := hp
    subst v
    obtain ⟨⟨⟩, _, hn, h₃⟩ := bind_ok h₂
    obtain ⟨ha, rfl⟩ := need_ok hn
    cases h₃
    exact ⟨⟨hj, ht, hm, beq_iff_eq.mp ha⟩, rfl⟩

private theorem returnRest_ok (he : returnRest cx c as s = .ok (rest, t)) :
    ReturnOk cx c as rest ∧ t = s := by
  unfold returnRest at he
  cases hx : exitOf cx .ok with
  | none => rw [hx] at he; cases he
  | some x =>
    rw [hx] at he
    obtain ⟨⟨⟩, u, hf, h₁⟩ := bind_ok he
    obtain ⟨ht, hu⟩ := needFits_ok hf
    subst u
    cases hr : takeS c.held as (cx.sig.ownPos cx.c.outputs).toList with
    | some r =>
      rw [hr] at h₁
      cases h₁
      exact ⟨⟨by simp [hx], hr, by simpa using ht.1⟩, rfl⟩
    | none => rw [hr] at h₁; cases h₁

private theorem checkExit_ok {a : Atom} (he : checkExit cx .fault a s = .ok ((), t)) :
    (exitOf cx .fault).isSome ∧ t = s := by
  unfold checkExit at he
  obtain ⟨⟨⟩, u, hn, h₁⟩ := bind_ok he
  obtain ⟨hx, hu⟩ := need_ok hn
  subst u
  obtain ⟨_, _, hk, h₂⟩ := bind_ok h₁
  obtain ⟨_, rfl⟩ := need_ok h₂
  refine ⟨hx, ?_⟩
  cases a with
  | var => cases hk; rfl
  | lit l => cases l <;> cases hk <;> rfl

private theorem leave_vars (held : List (Nat × VarId)) (d : Nat) (keep : List VarId) :
    (leaveToS held d keep).1.map Prod.snd = held.map Prod.snd := by
  simp only [leaveToS, List.map_map]
  apply List.map_congr_left
  rintro ⟨l, x⟩ _
  simp only [Function.comp]
  split <;> rfl

private theorem jump_ctl (hw : WF c s) (hj : JumpOk s.T c h as j) :
    CtlOk cx (jumpCfg c j h as) s := by
  have hn : ((leaveToS c.held j.lvl (heldArgs j as)).1.map Prod.snd).Nodup := by
    rw [leave_vars]
    exact hw.held
  have hf := filter_due (d := j.lvl) hn
  refine ⟨j, hj.find, hj.typed, ?_, hf.trans hj.arrive⟩
  rintro ⟨m, a⟩ hm
  have ha := hj.held _ hm
  simp only [jumpCfg, leaveToS] at hf ⊢
  rw [hf]
  cases a with
  | lit => exact ha
  | var x =>
    rw [Bool.eq_iff_iff] at ha ⊢
    simp only [heldVar, List.any_eq_true, beq_iff_eq] at ha ⊢
    rw [← ha]
    simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨⟨⟨l, y⟩, hy, rfl⟩, _⟩, he⟩
      exact ⟨(l, y), hy, by split at he <;> exact he⟩
    · rintro ⟨⟨l, y⟩, hy, he⟩
      change y = x at he
      subst y
      have hmode := bne_iff_ne.mp (ha.mp ⟨_, hy, rfl⟩)
      have hk : x ∈ heldArgs j as :=
        List.mem_filterMap.mpr ⟨(m, .var x), hm, by simp [hmode, argVar]⟩
      refine ⟨_, ⟨⟨(l, x), hy, rfl⟩, ?_⟩, ?_⟩
      · simp [hk]; split <;> omega
      · split <;> rfl

private theorem jump_wf (hw : WF c s) (ha : atomVars as ⊆ c.kept) :
    WF (jumpCfg c j h as) s := by
  refine ⟨fun v hv => hw.kept v ?_, hw.joins, ?_, by simp [jumpCfg]⟩
  · have ht : v ∈ (leaveToS c.held j.lvl (heldArgs j as)).2 → v ∈ c.held.map Prod.snd := by
      rw [leaveToS_todo, List.mem_reverse]
      exact fun hx => (List.filter_sublist.map Prod.snd).subset hx
    have harg : v ∈ atomVars as → v ∈ c.kept := fun hx => ha hx
    simp only [jumpCfg, Cfg.kept, Cfg.live, SCtl.vars, SNext.vars, List.flatMap_nil,
      List.append_nil, List.mem_eraseDups, List.mem_append, leave_vars] at harg hv ⊢
    grind only
  · simpa only [jumpCfg, leave_vars] using hw.held

private theorem exit_wf {k : ExitKind} (hw : WF c s) (ha : atomVars as ⊆ c.kept)
    (hr : rest.Sublist c.held) : WF (exitBy cx c k as rest) s := by
  unfold exitBy
  split
  all_goals
    refine ⟨fun v hv => hw.kept v ?_, by simp [exitCfg], hw.held, by simp [exitCfg]⟩
    have hrest : v ∈ rest.map Prod.snd → v ∈ c.held.map Prod.snd :=
      fun hm => (hr.map Prod.snd).subset hm
    have harg : v ∈ atomVars as → v ∈ c.kept := fun hx => ha hx
    simp only [exitCfg, Cfg.kept, Cfg.live, SCtl.vars, SNext.vars, Array.toList_empty,
      List.filterMap_nil, List.flatMap_nil, List.append_nil, List.nil_append, List.mem_eraseDups,
      List.mem_append, List.mem_reverse, show atomVars [] = [] from rfl] at harg hv ⊢
    grind only

private theorem plan_wf {cv : VarId} {sid : UInt32} {k : List SFrame}
    (hw : WF c s) (ha : atomVars as ⊆ c.kept) (hk : k ⊆ c.sk) :
    WF { c with ctl := .plan cv sid (.done as), sk := k } s := by
  refine ⟨fun v hv => hw.kept v ?_, hw.joins, hw.held, fun b l hm => hw.outs b l (hk hm)⟩
  have harg : v ∈ atomVars as → v ∈ c.kept := fun hx => ha hx
  have hsk : v ∈ k.flatMap SFrame.vars → v ∈ c.sk.flatMap SFrame.vars := by
    intro hm
    obtain ⟨f, hf, hvf⟩ := List.mem_flatMap.mp hm
    exact List.mem_flatMap.mpr ⟨f, hk hf, hvf⟩
  simp only [Cfg.kept, Cfg.live, SCtl.vars, SPlanNext.vars, List.mem_eraseDups,
    List.mem_append] at harg hv ⊢
  grind only

variable {code : List Stmt × Edge} {k : List SFrame}

/-- A successful check leaves the state and code of one smaller call. The
step must still hold with the types of every final state that keeps the call. -/
private def Leaves (cx : LCx) (c : Cfg) (s : GS) (code : List Stmt × Edge) (t : GS) : Prop :=
  ∃ d, gen cx d s = .ok (code, t) ∧ GenLt cx d c ∧ WF d s ∧ CtlOk cx d s ∧ d.sk ⊆ c.sk ∧
    ∀ sf : GS, (∀ v ∈ c.kept, sf.T v = s.T v) → SStep cx (sf.entry cx) sf.T sf.W c d

private theorem jump_step (hw : WF c s) (ha : atomVars as ⊆ c.kept) (hm : 0 < c.msr)
    (step : ∀ (sf : GS) j, JumpOk sf.T c h as j →
      SStep cx (sf.entry cx) sf.T sf.W c (jumpCfg c j h as))
    (he : (checkJump cx c h as >>= fun j => gen cx (jumpCfg c j h as)) s = .ok (code, t)) :
    Leaves cx c s code t := by
  obtain ⟨j, u, hcheck, hg⟩ := bind_ok he
  obtain ⟨hj, hu⟩ := checkJump_ok hcheck
  subst u
  refine ⟨jumpCfg c j h as, hg, .left _ _ hm, jump_wf hw ha, jump_ctl hw hj,
    List.nil_subset _, ?_⟩
  intro sf hT
  refine step sf j ⟨hj.find, ⟨hj.typed.1, ?_⟩, hj.held, hj.arrive⟩
  rintro ⟨a, ty⟩ hp x hx
  have hx' : .var x ∈ as := hx ▸ (List.of_mem_zip hp).1
  exact (hT x (ha (mem_atomVars.mpr hx'))).trans (hj.typed.2 _ hp x hx)

private theorem exit_lt {kind : ExitKind} (hm : 0 < c.msr) :
    GenLt cx (exitBy cx c kind as rest) c := by
  apply Prod.Lex.left
  simpa only [Cfg.msr, exitBy_sz, exitBy_sk, skSz, Nat.add_zero] using hm

private theorem return_step (hw : WF c s) (ha : atomVars as ⊆ c.kept) (hk : k ⊆ c.sk)
    (hm : 1 + skSz k ≤ c.msr) (hf : c.ctl.flag = 1)
    (step : ∀ (sf : GS) rest, ReturnOk cx c as rest →
      SStep cx (sf.entry cx) sf.T sf.W c
        (checkedCfg cx { c with sk := k } (.done as) (exitBy cx c .ok as rest)))
    (he : (do
      let rest ← returnRest cx c as
      match planVar cx c with
      | some (cv, sid) => gen cx { c with ctl := .plan cv sid (.done as), sk := k }
      | none => gen cx (exitBy cx c .ok as rest)) s = .ok (code, t)) :
    Leaves cx c s code t := by
  obtain ⟨rest, u, hcheck, hg⟩ := bind_ok he
  obtain ⟨hr, hu⟩ := returnRest_ok hcheck
  subst u
  have hs := fun sf => step sf rest hr
  have hp : planVar cx { c with sk := k } = planVar cx c := rfl
  simp only [checkedCfg, hp] at hs
  cases hplan : planVar cx c with
  | none =>
    rw [hplan] at hs hg
    refine ⟨exitBy cx c .ok as rest, hg, exit_lt (by omega), exit_wf hw ha (takeS_sublist hr.2.1),
      ?_, by rw [exitBy_sk]; exact List.nil_subset _, fun sf _ => hs sf⟩
    unfold exitBy
    split <;> exact ⟨hr.1, hr.2.2⟩
  | some p =>
    rcases p with ⟨cv, sid⟩
    rw [hplan] at hs hg
    refine ⟨{ c with ctl := .plan cv sid (.done as), sk := k }, hg, ?_, plan_wf hw ha hk,
      hplan, hk, fun sf _ => hs sf⟩
    simp only [GenLt, Prod.lex_def, hf]
    simp only [Cfg.msr, SCtl.sz, SPlanNext.w, SCtl.todo, SCtl.rank, SCtl.flag] at hm ⊢
    omega

private theorem ret_args (hc : c.ctl = .ret as) : atomVars as ⊆ c.kept := by
  intro v hv
  apply List.mem_append_left
  rw [Cfg.live, List.mem_eraseDups, hc]
  exact List.mem_append_right _ hv

private theorem fail_step {a : Atom} (hw : WF c s) (hc : c.ctl = .ret [a]) (hk : c.sk = .fail :: k)
    (he : (do checkExit cx .fault a; gen cx (exitBy cx c .fault [a] c.held)) s = .ok (code, t)) :
    Leaves cx c s code t := by
  obtain ⟨⟨⟩, u, hcheck, hg⟩ := bind_ok he
  obtain ⟨hx, hu⟩ := checkExit_ok hcheck
  subst u
  refine ⟨exitBy cx c .fault [a] c.held, hg, exit_lt ?_, exit_wf hw (ret_args hc) (.refl _),
    ?_, by rw [exitBy_sk]; exact List.nil_subset _, fun _ _ => .failRet hc hk⟩
  · simp [Cfg.msr, hc, SCtl.sz]; omega
  · unfold exitBy
    split <;> exact ⟨hx, rfl⟩

private theorem done_args {a : Atom} {done : List Atom} {f : SFrame}
    (hc : c.ctl = .ret [a]) (hk : c.sk = f :: k) (hf : f.vars = atomVars done) :
    atomVars (done ++ [a]) ⊆ c.kept := by
  intro v hv
  rw [mem_atomVars, List.mem_append, ← mem_atomVars, ← mem_atomVars] at hv
  rcases hv with hd | ha
  · apply List.mem_append_left
    apply mem_live_sk
    rw [hk, List.flatMap_cons, hf]
    exact List.mem_append_left _ hd
  · exact ret_args hc ha

private theorem leave_cases (hl : LeaveCfg c) (hw : WF c s) (hg : gen cx c s = .ok (code, t)) :
    Leaves cx c s code t := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  simp only [LeaveCfg] at hl
  split at hl
  all_goals try contradiction
  all_goals rw [gen.eq_def] at hg
  · rename_i h
    refine jump_step (h := h) (as := []) hw (List.nil_subset _) ?_ (fun _ _ => .jump0 rfl) hg
    simp only [Cfg.msr, SCtl.sz, Expr.sz, Expr.szs]; omega
  · refine return_step (as := []) hw (List.nil_subset _) (.refl _) ?_ rfl (fun _ _ => .ret0 rfl) hg
    simp only [Cfg.msr, SCtl.sz, Expr.sz, Expr.szs]; omega
  · rename_i as
    exact return_step (as := as) hw (ret_args rfl) (.refl _) (Nat.le_refl _) rfl
      (fun _ _ => .top rfl rfl) hg
  · rename_i as h done k
    match as with
    | [] | _ :: _ :: _ => cases hg
    | [a] =>
      refine jump_step (h := h) (as := done ++ [a]) hw (done_args rfl rfl rfl) ?_
        (fun _ _ => .jumpDone rfl rfl) hg
      simp only [Cfg.msr, SCtl.sz]; omega
  · rename_i as done k
    match as with
    | [] | _ :: _ :: _ => cases hg
    | [a] =>
      refine return_step (as := done ++ [a]) (k := k) hw (done_args rfl rfl rfl)
        (List.subset_cons_of_subset _ (.refl _)) ?_ rfl (fun _ _ => .retDone rfl rfl) hg
      simp only [Cfg.msr, SCtl.sz, skSz, SFrame.sz, Expr.szs]; omega
  · rename_i as k
    match as with
    | [] | _ :: _ :: _ => cases hg
    | [a] => exact fail_step hw rfl rfl hg

theorem p28 : GenLeaveGoal := by
  intro fresh cx c _ hl ih s ss ed t hs hw _ hg
  obtain ⟨d, hd, hlt, hw', hctl, hsk, hstep⟩ := leave_cases hl hw hg
  obtain ⟨ht, hrest⟩ := ih d hlt s ss ed t hs hw' hctl hd
  refine ⟨ht, fun sf hk hp => ?_⟩
  obtain ⟨hi, hb⟩ := hrest sf hk (fun b live hm => hp b live (hsk hm))
  have grows := (fresh cx c s ss ed t hs.toSized hg).1.toGrows.trans hk.toGrows
  exact ⟨.silent (hstep sf (fun v hv => grows.T_eq hs.toSized (hw.kept v hv))) hi, hb⟩

end CoreE.Problems
