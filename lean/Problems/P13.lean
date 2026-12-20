import Problems.Goals

namespace CoreE.Problems
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {σ : Nat → VarId} {st : State} {c : Cfg} {fr : CoreK.Frame} {vs : List EVar}

private theorem eraseDups_sublist_nodup (ls : List Label) :
    ls.eraseDups.Sublist ls ∧ ls.eraseDups.Nodup := by
  match ls with
  | [] => simp
  | a :: as =>
    have : (as.filter fun b => !(b == a)).length < as.length + 1 :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    obtain ⟨hs, hn⟩ := eraseDups_sublist_nodup (as.filter fun b => !(b == a))
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨(hs.trans List.filter_sublist).cons_cons a, by simp [List.mem_eraseDups], hn⟩
termination_by ls.length

private theorem scope_join {e : EEntry} {ls : List Label}
    {defs : List (Label × List JParam × Expr)} {x : Expr}
    (h : scopeOk e vs ls (.join defs x) = .ok ()) :
    (defs.map (·.1)).Nodup ∧ (∀ l ∈ defs.map (·.1), l ∉ ls) ∧
    scopeDefs e vs (ls ++ defs.map (·.1)) defs = .ok () ∧
    scopeOk e vs (ls ++ defs.map (·.1)) x = .ok () := by
  rw [scopeOk] at h
  split at h
  · rename_i hls
    rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hls
    obtain ⟨hs, hn⟩ := eraseDups_sublist_nodup (defs.map (·.1))
    rw [hs.eq_of_length hls.1] at hn
    simp only [except_bind_ok] at h
    exact ⟨hn, fun l hl => by simpa using hls.2 l hl, h.2⟩
  · cases h

private theorem join_labels {defs : List (Label × List JParam × Expr)} {b : BlockId}
    {live : List VarId} {atK : List (EVar × VarId)} {plans : List Plan}
    (hj : JoinOk cx ke T W c defs b live atK plans) :
    (c.joins ++ plans.map (·.info)).map (·.label) = c.joins.map (·.label) ++ defs.map (·.1) := by
  rw [List.map_append]
  congr 1
  have h : ((defs.zip plans).map Prod.snd).map (fun p => p.info.label) =
      ((defs.zip plans).map Prod.fst).map Prod.fst := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun d hd => (hj.plan d hd).1
  rw [List.map_snd_zip (Nat.le_of_eq hj.len), List.map_fst_zip (Nat.le_of_eq hj.len.symm)] at h
  rw [List.map_map]
  exact h

private theorem agree_forget {x : CoreE.Ctx} {gam : Array (Option Atom)} (h : Agree x gam vs)
    (ks : List VarId) : Agree x (forget gam ks) vs := by
  intro v hv a ha
  rw [forget, Array.getElem?_map] at ha
  obtain ⟨val, he, hv'⟩ := Option.map_eq_some_iff.mp ha
  apply h v hv a
  rw [he]
  match val with
  | none => contradiction
  | some (.lit _) => exact congrArg some hv'
  | some (.var z) =>
    by_cases hz : z ∈ ks
    · simp [hz] at hv'
    · simpa [hz] using hv'

private theorem impl_eval {e : Expr} {ss : List Stmt} {ed : Edge}
    (hi : Impl cx ke T W c ss ed) (hc : c.ctl = .eval e) :
    ∃ c', SStep cx ke T W c c' ∧ Impl cx ke T W c' ss ed := by
  cases hi with
  | silent hs hi => exact ⟨_, hs, hi⟩
  | _ => simp_all

private theorem match_push {x : Expr} {f : CoreE.Frame} {sk : List SFrame} {js : List JInfo} {lvl : Nat}
    (M : Match cx ke T W eid σ st c fr vs)
    (code : CodeAt cx ke T W st.store { c with ctl := .eval x, sk := sk, joins := js, lvl := lvl } fr)
    (hx : scopeOk cx.e vs (js.map (·.label)) x = .ok ())
    (hf : f.evs = []) (hd : depth (f :: st.kont) = lvl)
    (hk : KontRel cx ke T W (Match.ctx σ st c fr) (f :: st.kont) sk js vs)
    (hl : (js.map (·.label)).Nodup) :
    Match cx ke T W eid σ { st with ctl := .eval x, kont := f :: st.kont }
      { c with ctl := .eval x, sk := sk, joins := js, lvl := lvl } fr vs := by
  refine { M with
    code := code
    ctl := rfl
    todo := fun _ _ h => by cases h
    wellScoped := by intro e he; cases he; exact hx
    ctlTags := by simp [Ctl.evs]
    kontTags := ?_
    depth := hd
    kont := ⟨vs, fun _ h => h, hk⟩
    labels := hl }
  intro g hg ev hev
  rcases List.mem_cons.mp hg with rfl | hg
  · rw [hf] at hev; cases hev
  · exact M.kontTags g hg ev hev

theorem p13 : PushGoal := by
  rintro cx ke T W eid es h ⟨st, tr⟩ y _ ⟨htr, hst, hsto, hm⟩ hrun ⟨e, hc, he⟩
  simp only at hrun hc htr hst hsto hm
  obtain ⟨c, fr, hstack, hm⟩ := hm hrun
  rcases hm with ⟨σ, vs, M⟩ | M
  case inr =>
    obtain ⟨_, _, _, _, _, _, hx, -⟩ := M.next
    rw [hc] at hx; cases hx
  left
  rw [tE_quiet hrun (by simp [eventE, hc]) (by simp [waitsE, hc])]
  simp only [stepE, hrun, hc]
  obtain ⟨hstatus, hstore, hμ⟩ : (evalE cx.p cx.e st e).status = st.status ∧
      (evalE cx.p cx.e st e).store = st.store ∧
      μE (evalE cx.p cx.e st e, tr) < μE (st, tr) := by
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩
      <;> simp [μE, evalE, hc, Ctl.sz, Expr.sz, Expr.szs, kontSz, Frame.sz] <;> omega
  have hcc : c.ctl = .eval e := by
    have hctl := M.ctl
    rw [hc] at hctl
    cases hcl : c.ctl <;> rw [hcl] at hctl <;> simp [CtlRel] at hctl
    rw [hctl]
  -- The silent step changes the configuration that implements the same remaining code.
  obtain ⟨blk, hblk, hi⟩ := codeAt_eval M.code hcc
  obtain ⟨c', hs, hi'⟩ := impl_eval hi hcc
  have code : CodeAt cx ke T W st.store c' fr := Or.inl ⟨blk, hblk, hi'⟩
  refine ⟨⟨htr, hstatus.trans hst, hstore.trans hsto,
    fun _ => ⟨c', fr, hstack, Or.inl ⟨σ, vs, ?_⟩⟩⟩, hμ⟩
  have hscope := M.wellScoped e hc
  have kont := M.kont
  simp only [KontOk, hcc] at kont
  obtain ⟨vf, hvf, hk⟩ := kont
  cases hs with
  | @case x _ _ _ h hlive hbase =>
    rw [hcc] at h; cases h
    rw [scopeOk, except_bind_ok] at hscope
    refine match_push M code hscope.1 rfl M.depth (.frame rfl hscope.2 hvf ?_) M.labels
    -- At the merge, only the names left in the case base need to agree.
    refine .outCase (base := caseBase c x) hlive hbase hk ?_ M.depth
    exact agree_forget (vs := vf) (fun v hv => M.agree v (hvf v hv)) _
  | join h hj =>
    rw [hcc] at h; cases h
    obtain ⟨hnodup, hfresh, hdefs, hx⟩ := scope_join hscope
    refine match_push M code ?_ rfl M.depth
      (.outJoin hj hk hvf (agree_forget M.agree _) M.depth hdefs hnodup hfresh) ?_
    · rw [join_labels hj]; exact hx
    · rw [join_labels hj, List.nodup_append]
      exact ⟨M.labels, hnodup, fun a ha b hb hab => hfresh b hb (hab ▸ ha)⟩
  | @replace x _ _ h hg _ =>
    rw [hcc] at h; cases h
    by_cases hx : x ∈ vs
    · simp [scopeOk, hx] at hscope
      exact match_push M code hscope rfl M.depth (.frame ⟨rfl, M.agree x hx _ hg⟩ hx hvf hk) M.labels
    · simp [scopeOk, hx] at hscope
  | scope h =>
    rw [hcc] at h; cases h
    rw [scopeOk] at hscope
    exact match_push M code hscope rfl (congrArg Nat.succ M.depth) (.frame trivial trivial hvf hk) M.labels
  | values0 h =>
    rw [hcc] at h; cases h
    exact { M with
      code := code
      ctl := LRel.nil
      todo := fun _ _ h => by cases h
      wellScoped := by intro _ he'; cases he'
      ctlTags := by simp [evalE, Ctl.evs]
      kont := ⟨vf, hvf, hk⟩ }
  | op0 h =>
    rw [hcc] at h; cases h
    exact { M with
      code := code
      ctl := ⟨rfl, LRel.nil⟩
      todo := fun _ _ h => by cases h
      wellScoped := by intro _ he'; cases he'
      ctlTags := by simp [evalE, Ctl.evs]
      kont := ⟨vf, hvf, hk⟩ }
  | _ => simp_all <;> subst e <;> simp at he

end CoreE.Problems
