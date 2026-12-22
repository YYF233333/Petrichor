/-
Theorem 2, step 5: the branches of `gen` that emit nothing and go on from
one configuration (`SStep`).
-/
import CoreE.Proof.GenFresh

namespace CoreE
open CoreK

variable {cx : LCx} {c : Cfg} {s : GS} {α : Type} {res : α × GS}

private theorem resolve_bind {a : Atom} {k : Atom → GenM α}
    (h : (resolve cx c a >>= k) s = .ok res) :
    ∃ a', Res c.gam a a' ∧ k a' s = .ok res := by
  cases a with
  | var x =>
    rw [resolve] at h
    split at h
    · rename_i a' he
      exact ⟨a', he, h⟩
    · contradiction
  | lit l =>
    rw [resolve] at h
    split at h
    · rename_i he
      exact ⟨_, ⟨he, rfl⟩, h⟩
    · contradiction

private theorem need_bind {b : Bool} {msg : String} {k : Unit → GenM α}
    (h : (need b msg >>= k) s = .ok res) :
    b = true ∧ k () s = .ok res := by
  cases b
  · contradiction
  · exact ⟨rfl, h⟩

private theorem unmoved_read (cx : LCx) (c : Cfg) (as : List Atom) (s : GS) :
    ∃ b, unmoved cx c as s = .ok (b, s) := by
  induction as with
  | nil => exact ⟨true, rfl⟩
  | cons a as ih =>
    rw [unmoved, List.forIn_cons]
    cases a with
    | lit _ => exact ih
    | var x =>
      simp only [varTyG, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        pure, StateT.pure, Except.bind, Except.pure]
      by_cases hm : (cx.sig.owns (s.tys[x.toNat]?.getD noRef) && !heldVar c.held (.var x)) = true
      · rw [ite_eq_left hm]
        exact ⟨false, rfl⟩
      · rw [ite_eq_right hm]
        exact ih

private theorem after_unmoved {as : List Atom} {msg : String} {k : GenM α}
    (h : (do need (← unmoved cx c as) msg; k) s = .ok res) : k s = .ok res := by
  obtain ⟨b, hb⟩ := unmoved_read cx c as s
  simp only [bind, StateT.bind, hb, Except.bind] at h
  cases b
  · contradiction
  · exact h

variable {result : (List Stmt × Edge) × GS}

private def Delegates (cx : LCx) (c : Cfg) (s : GS) (result : (List Stmt × Edge) × GS) : Prop :=
  ∃ d, (∀ ke T W, SStep cx ke T W c d) ∧ gen cx d s = .ok result

private theorem eval_step {e : Expr} (hc : c.ctl = .eval e) (hs : SilentCfg c)
    (h : gen cx c s = .ok result) : Delegates cx c s result := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  simp only at hc
  subst ctl
  rw [gen.eq_def] at h
  cases e with
  | atom a =>
    obtain ⟨a', hr, hg⟩ := resolve_bind h
    exact ⟨_, fun _ _ _ => .atom rfl hr, hg⟩
  | values es =>
    cases es with
    | nil => exact ⟨_, fun _ _ _ => .values0 rfl, h⟩
    | cons x xs => exact ⟨_, fun _ _ _ => .values rfl, h⟩
  | let_ => exact ⟨_, fun _ _ _ => .let_ rfl, h⟩
  | seq => exact ⟨_, fun _ _ _ => .seq rfl, h⟩
  | scope => exact ⟨_, fun _ _ _ => .scope rfl, h⟩
  | op o es l =>
    cases es with
    | nil => exact ⟨_, fun _ _ _ => .op0 rfl, h⟩
    | cons x xs => exact ⟨_, fun _ _ _ => .op rfl, h⟩
  | await => exact ⟨_, fun _ _ _ => .await rfl, h⟩
  | case | join => contradiction
  | replace x y =>
    obtain ⟨a, hr, h⟩ := resolve_bind h
    obtain ⟨hv, hg⟩ := need_bind h
    cases a with
    | lit _ => contradiction
    | var v => exact ⟨_, fun _ _ _ => .replace rfl hr hv, hg⟩
  | jump _ es =>
    cases es with
    | nil => contradiction
    | cons x xs => exact ⟨_, fun _ _ _ => .jump rfl, h⟩
  | ret es =>
    cases es with
    | nil => contradiction
    | cons x xs => exact ⟨_, fun _ _ _ => .ret rfl, h⟩
  | fail => exact ⟨_, fun _ _ _ => .fail rfl, h⟩

private theorem ret_step {as : List Atom} (hc : c.ctl = .ret as) (hs : SilentCfg c)
    (h : gen cx c s = .ok result) : Delegates cx c s result := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  simp only at hc
  subst ctl
  rcases sk with _ | ⟨f, k⟩
  · contradiction
  rw [gen.eq_def] at h
  cases f with
  | values done rest =>
    rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> try contradiction
    cases rest with
    | nil => exact ⟨_, fun _ _ _ => .valuesDone rfl rfl, after_unmoved h⟩
    | cons x xs => exact ⟨_, fun _ _ _ => .valuesNext rfl rfl, h⟩
  | let_ =>
    obtain ⟨hl, hg⟩ := need_bind h
    exact ⟨_, fun _ _ _ => .letRet rfl rfl (eq_of_beq hl), hg⟩
  | seq => exact ⟨_, fun _ _ _ => .seqRet rfl rfl, h⟩
  | scope => exact ⟨_, fun _ _ _ => .scopeRet rfl rfl, h⟩
  | op o l done rest =>
    rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> try contradiction
    cases rest with
    | nil => exact ⟨_, fun _ _ _ => .opDone rfl rfl, after_unmoved h⟩
    | cons x xs => exact ⟨_, fun _ _ _ => .opNext rfl rfl, h⟩
  | await l =>
    rcases as with _ | ⟨t, _ | ⟨_, _⟩⟩ <;> try contradiction
    refine ⟨_, fun _ _ _ => .awaitRet rfl rfl, ?_⟩
    dsimp only [checkedCfg, planVar] at h ⊢
    split <;> rename_i hp <;> rw [hp] at h <;> exact h
  | jump _ _ rest =>
    cases rest with
    | nil => contradiction
    | cons x xs =>
      rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> try contradiction
      exact ⟨_, fun _ _ _ => .jumpNext rfl rfl, h⟩
  | ret _ rest =>
    cases rest with
    | nil => contradiction
    | cons x xs =>
      rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> try contradiction
      exact ⟨_, fun _ _ _ => .retNext rfl rfl, h⟩
  | replace =>
    rcases as with _ | ⟨(_ | r), _ | ⟨_, _⟩⟩ <;> try contradiction
    obtain ⟨hr, h⟩ := need_bind h
    obtain ⟨hx, hg⟩ := need_bind h
    obtain ⟨hv, hn⟩ := Bool.and_eq_true_iff.mp hr
    exact ⟨_, fun _ _ _ => .replaceRet rfl rfl hv (by simpa using hn) hx, hg⟩
  | case | fail | out => contradiction

variable {d : Cfg} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg}

private theorem step_lt (hs : SilentCfg c) (st : SStep cx ke T W c d) : GenLt cx d c := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  cases st <;> simp only at * <;> subst_vars <;> try contradiction
  case' awaitRet => unfold checkedCfg; split
  all_goals
    simp only [GenLt, Prod.lex_def, Cfg.msr, SCtl.sz, skSz, SFrame.sz, Expr.sz, Expr.szs,
      scopeCfg, replaceCfg, SNext.w, SPlanNext.w, SCtl.todo, SCtl.rank, SCtl.flag, true_and]
    omega

private theorem mem_gam {gam : Array (Option Atom)} {v : VarId} :
    v ∈ atomVars (gam.toList.filterMap id) ↔ some (.var v) ∈ gam := by
  simp [mem_atomVars, List.mem_filterMap]

private theorem mem_forget {gam : Array (Option Atom)} {ks : List VarId} {a : Atom}
    (h : some a ∈ forget gam ks) : some a ∈ gam := by
  rw [forget, Array.mem_map] at h
  obtain ⟨b, hb, he⟩ := h
  split at he
  · split at he
    · contradiction
    · rwa [← he]
  · rwa [← he]

private theorem mem_bindG {gam : Array (Option Atom)} {xs : List EVar} {as : List Atom} {a : Atom}
    (h : some a ∈ bindG gam xs as) : some a ∈ gam ∨ a ∈ as := by
  induction xs generalizing gam as with
  | nil => exact .inl h
  | cons x xs ih =>
    cases as with
    | nil => exact .inl h
    | cons b as =>
      rw [bindG] at h
      rcases ih h with hm | hm
      · obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hm
        rw [Array.getElem?_setIfInBounds] at hi
        split at hi
        · split at hi
          · cases hi; exact .inr (List.mem_cons_self ..)
          · contradiction
        · exact .inl (Array.mem_of_getElem? hi)
      · exact .inr (List.mem_cons_of_mem _ hm)

private theorem scope_vars (held : List (Nat × VarId)) (lvl : Nat) (vs : List VarId) :
    (leaveToS held lvl vs).1.map (·.2) = held.map (·.2) := by
  simp only [leaveToS, List.map_map]
  apply List.map_congr_left
  rintro ⟨l, x⟩ _
  simp only [Function.comp_apply]
  split <;> rfl

private theorem scope_due {held : List (Nat × VarId)} {lvl : Nat} {vs : List VarId} {v : VarId}
    (h : v ∈ (leaveToS held lvl vs).2) : v ∈ held.map (·.2) := by
  rw [leaveToS_todo, List.mem_reverse] at h
  exact (List.filter_sublist.map _).subset h

private theorem replace_vars (c : Cfg) (r xk : VarId) :
    (replaceHeld c r xk).map (·.2) =
      ((c.held.map (·.2)).filter (· != r)).map (fun v => if v == xk then r else v) ++ [xk] := by
  simp only [replaceHeld, List.map_append, List.map_cons, List.map_nil, List.filter_map, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨l, x⟩ _
  simp only [Function.comp_apply]
  split <;> rfl

private theorem replace_nodup {c : Cfg} {r xk : VarId} (hn : (c.held.map (·.2)).Nodup) (hne : r ≠ xk) :
    ((replaceHeld c r xk).map (·.2)).Nodup := by
  rw [replace_vars]
  refine List.nodup_append.mpr ⟨?_, by simp, ?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter _ hn)
    intro a b ha hb hab
    simp only [List.mem_filter, bne_iff_ne] at ha hb
    simp only [beq_iff_eq]
    grind
  · intro a ha b hb
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    simp only [List.mem_singleton] at hb
    subst b
    split
    · exact hne
    · simpa using ‹¬(v == xk) = true›

private theorem atomVars_append (as bs : List Atom) :
    atomVars (as ++ bs) = atomVars as ++ atomVars bs := List.filterMap_append

private theorem step_live (hs : SilentCfg c) (st : SStep cx ke T W c d) : d.live ⊆ c.live := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  cases st <;> simp only at * <;> subst_vars <;> try contradiction
  case' awaitRet => unfold checkedCfg; split
  all_goals
    intro v hv
    simp only [Cfg.live, scopeCfg, replaceCfg, List.mem_eraseDups, SCtl.vars, SNext.vars,
      SPlanNext.vars, List.flatMap_cons, SFrame.vars, atomVars_append, List.nil_append, List.append_nil,
      scope_vars, List.mem_append, mem_gam, show atomVars [] = [] from rfl] at hv ⊢
    try exact hv
  case atom a a' hr =>
    rcases hv with h | h
    · exact h
    rw [mem_atomVars, List.mem_singleton] at h
    subst a'
    cases a with
    | var x => exact .inl (.inl (.inl (Array.mem_of_getElem? hr)))
    | lit _ => simp [Res] at hr
  case replace x y xk hx _ =>
    have := Array.mem_of_getElem? hx
    rw [List.mem_singleton] at hv
    grind only
  case letRet =>
    rw [mem_atomVars]
    grind only [→ mem_bindG, → mem_forget]
  case scopeRet => grind only [→ scope_due]
  case replaceRet =>
    simp only [replace_vars, List.mem_append, mem_atomVars, List.mem_singleton, Atom.var.injEq] at hv ⊢
    grind only [→ mem_forget, = List.mem_map, = List.mem_filter]
  all_goals grind only

private theorem step_ready (hs : SilentCfg c) (st : SStep cx ke T W c d) (hw : WF c s) :
    d.joins = c.joins ∧ (∀ b l, SFrame.out b l ∈ d.sk → SFrame.out b l ∈ c.sk) ∧
    (d.held.map (·.2)).Nodup ∧ CtlOk cx d s := by
  rcases c with ⟨ctl, gam, held, joins, lvl, sk, runCtx, ctxVar⟩
  cases st <;> dsimp only at * <;> subst_vars <;> try contradiction
  case' awaitRet => unfold checkedCfg; split
  all_goals
    refine ⟨rfl, fun b l hm => ?_, ?_, ?_⟩
    · simpa [scopeCfg, replaceCfg] using hm
    · first
      | exact hw.held
      | simpa only [scopeCfg, scope_vars] using hw.held
      | exact replace_nodup hw.held (by assumption)
    · first
      | exact True.intro
      | exact ‹planVar cx _ = some _›

theorem genOk_silent : GenStep SilentCfg := by
  intro cx c _ hs ih s ss ed s' hok hw _ hg
  have hd : Delegates cx c s ((ss, ed), s') := by
    cases hc : c.ctl with
    | eval e => exact eval_step hc hs hg
    | ret as => exact ret_step hc hs hg
    | _ => simp [SilentCfg, hc] at hs
  obtain ⟨d, hstep, hd⟩ := hd
  have st := hstep (s.entry cx) s.T s.W
  obtain ⟨hj, ho, hh, hctl⟩ := step_ready hs st hw
  have hw' : WF d s := by
    refine ⟨fun v hv => hw.kept v ?_, hj.symm ▸ hw.joins, hh, fun b l hm => hw.outs b l (ho b l hm)⟩
    rw [Cfg.kept, hj, List.mem_append] at hv
    exact List.mem_append.mpr (hv.imp (fun h => step_live hs st h) id)
  obtain ⟨hok', hrest⟩ := ih d (step_lt hs st) s ss ed s' hok hw' hctl hd
  refine ⟨hok', fun sf hk hp => ?_⟩
  obtain ⟨himpl, hrec⟩ := hrest sf hk (fun b l hm => hp b l (ho b l hm))
  exact ⟨.silent (hstep _ _ _) himpl, hrec⟩

end CoreE
