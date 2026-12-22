/-
Theorem 2, step 3: the steps Core-K does not mirror or mirrors without an
event: the pushes `StepPush.lean` leaves (`case`, `join`, `replace`, `scope`,
`values []`, `op o []`), the pops of frames that move no holding, and a
cleanup with nothing left before a return.
-/
import CoreE.Proof.Case

namespace CoreE
open CoreK

/-- The frames a value returns to with Core-K silent and no holding moving. -/
def silentFrame : Frame → Prop
  | .values .. | .op .. | .seq _ | .let_ .. => True
  | .jump _ _ (_ :: _) | .ret _ (_ :: _) => True
  | _ => False

section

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
  rw [scopeOk, Scope.scopeOk] at h
  split at h
  · rename_i hls
    rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hls
    obtain ⟨hs, hn⟩ := eraseDups_sublist_nodup (defs.map (·.1))
    rw [hs.eq_of_length hls.1] at hn
    simp only [except_bind_ok] at h
    exact ⟨hn, fun l hl => by simpa using hls.2 l hl, h.2⟩
  · cases h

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

/-- The pushes not yet proven: `case`, `join`, `replace`, `scope`,
`values []`, `op o []`. Core-K stays; the measure falls. -/
theorem step_push_rest :
    CaseGoal fun _ st => ∃ e, st.ctl = .eval e ∧
      ((∃ x arms, e = .case x arms) ∨ (∃ defs x, e = .join defs x) ∨ (∃ x y, e = .replace x y) ∨
        (∃ n x, e = .scope n x) ∨ e = .values [] ∨ ∃ o l, e = .op o [] l) := by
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
    rw [scopeOk, Scope.scopeOk, except_bind_ok] at hscope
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
    · simp [Scope.scopeOk, hx] at hscope
      exact match_push M code hscope rfl M.depth (.frame ⟨rfl, M.agree x hx _ hg⟩ hx hvf hk) M.labels
    · simp [Scope.scopeOk, hx] at hscope
  | scope h =>
    rw [hcc] at h; cases h
    rw [scopeOk, Scope.scopeOk] at hscope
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

end

section

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {σ : Nat → VarId} {st : State} {c : Cfg} {fr : CoreK.Frame} {vs : List EVar}
  {evs : List EV} {as : List Atom} {xs : List EVar}

private theorem match_let {b : Expr} (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .ret [])
    (ok : FrameOk cx.e vs (c.joins.map (·.label)) (.let_ xs b))
    (hr : LRel (VAgree (Match.ctx σ st c fr)) evs as) (len : xs.length = as.length)
    (tags : ∀ ev ∈ evs, ev.Below st.tags)
    (code : CodeAt cx ke T W st.store
      { c with ctl := .eval b, gam := bindG (forget c.gam (movedVars c.held as)) xs as } fr) :
    Match cx ke T W eid σ { st with ctl := .eval b, env := EEnv.bind st.env xs evs }
      { c with ctl := .eval b, gam := bindG (forget c.gam (movedVars c.held as)) xs as } fr (vs ++ xs) := by
  obtain ⟨vs', bind, body⟩ := ok
  obtain ⟨rfl, fresh⟩ := bind_names bind
  have kont := A.kont
  simp only [KontOk, hc] at kont
  obtain ⟨vk, sub, tail⟩ := kont
  have keep := keeps_bindE (x := Match.ctx σ st c fr) (xs := xs) (evs := evs)
    (V := c.sk.flatMap SFrame.vars) (n := st.tags) (vsE := vs)
    (fun v hv => (fresh v hv).2) (fun v _ ev he t => A.envTags v.toNat ev t he)
  exact { A with
    code := code
    ctl := rfl
    todo := fun _ _ h => by cases h
    wellScoped := by intro _ e; cases e; exact body
    ctlTags := by simp [Ctl.evs]
    agree := agree_bind (env := st.env) (agree_forget A.agree _) hr len
      (fun v hv => by rw [A.envESize]; exact (fresh v hv).1)
    envTags := bind_tags A.envTags tags
    envESize := (EEnv.size_bind ..).trans A.envESize
    kont := ⟨vk, fun v hv => List.mem_append_left _ (sub v hv),
      KontRel.keep keep tail (fun _ hz => hz) sub A.kontTags⟩ }

private theorem match_next {x : Expr} {f : CoreE.Frame} {sf : SFrame}
    (A : Agrees cx ke T W eid σ st c fr vs) (hc : c.ctl = .ret [])
    (code : CodeAt cx ke T W st.store { c with ctl := .eval x, sk := sf :: c.sk } fr)
    (scope : scopeOk cx.e vs (c.joins.map (·.label)) x = .ok ())
    (rel : FrameRel (Match.ctx σ st c fr) f sf) (ok : FrameOk cx.e vs (c.joins.map (·.label)) f)
    (tags : ∀ ev ∈ f.evs, ev.Below st.tags) (hd : depth (f :: st.kont) = depth st.kont) :
    Match cx ke T W eid σ { st with ctl := .eval x, kont := f :: st.kont }
      { c with ctl := .eval x, sk := sf :: c.sk } fr vs := by
  have kont := A.kont
  simp only [KontOk, hc] at kont
  obtain ⟨vk, sub, tail⟩ := kont
  refine { A with
    code := code
    ctl := rfl
    todo := fun _ _ h => by cases h
    wellScoped := by intro _ e; cases e; exact scope
    ctlTags := by simp [Ctl.evs]
    depth := hd.trans A.depth
    kont := ⟨vs, fun _ hv => hv, .frame rel ok sub tail⟩
    kontTags := ?_ }
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact tags
  · exact A.kontTags g hg

variable {f : CoreE.Frame} {k : List CoreE.Frame} {sf : SFrame} {sk : List SFrame}

-- The tail resumes in a subset of the frame's scope. In Agrees, `.ret []` selects

-- the ordinary KontOk clause until the step supplies the new control.
private theorem pop_frame (M : Match cx ke T W eid σ st c fr vs) (hc : c.ctl = .ret as)
    (ek : st.kont = f :: k) (sil : silentFrame f) (hn : ∀ b l r, c.sk ≠ .out b l :: r) :
    ∃ sf sk vf, c.sk = sf :: sk ∧ FrameRel (Match.ctx σ st c fr) f sf ∧
      FrameOk cx.e vf (c.joins.map (·.label)) f ∧
      Agrees cx ke T W eid σ { st with kont := k } { c with ctl := .ret [], sk := sk } fr vf := by
  have kont := M.kont
  simp only [KontOk, hc, ek] at kont
  obtain ⟨vf, sub, kr⟩ := kont
  have dep := M.depth
  have tags := M.kontTags
  rw [ek] at dep tags
  have hd : depth k = c.lvl := by cases f <;> first | exact dep | contradiction
  generalize esk : c.sk = frames at kr
  generalize ej : c.joins = joins at kr
  cases kr with
  | outCase | outJoin => exact absurd esk (hn _ _ _)
  | @frame _ sf _ sk _ _ vk rel ok sub' tail =>
    subst joins
    exact ⟨sf, sk, vf, rfl, rel, ok, { M.toAgrees with
      agree := fun v hv => M.agree v (sub v hv)
      depth := hd
      kontTags := fun g hg => tags g (List.mem_cons_of_mem _ hg)
      kont := ⟨vk, sub', tail⟩ }⟩

private theorem ret_step {store : Store} {x : CoreE.Ctx} (code : CodeAt cx ke T W store c fr)
    (hc : c.ctl = .ret as) (hsk : c.sk = sf :: sk) (rel : FrameRel x f sf) (sil : silentFrame f) :
    ∃ c', SStep cx ke T W c c' ∧ CodeAt cx ke T W store c' fr := by
  obtain ⟨blk, hb, hi⟩ := codeAt_first code (by simp [hc]) (by simp [hc])
  generalize he : blk.edge = ed at hi
  generalize hs : blk.stmts.toList.drop fr.pc = ss at hi
  cases hi with
  | silent step more => exact ⟨_, step, Or.inl ⟨blk, hb, by rw [he, hs]; exact more⟩⟩
  | case _ eq | out _ eq =>
    rw [hsk] at eq
    cases eq
    cases f <;> contradiction
  | _ => simp only [hc, reduceCtorEq] at *

private theorem one_value {a : Atom} (M : Match cx ke T W eid σ st c fr vs)
    (he : st.ctl = .ret evs) (hc : c.ctl = .ret [a]) (ek : st.kont = f :: k) :
    ∃ v, evs = [v] ∧ VAgree (Match.ctx σ st c fr) v a ∧
      ∀ ev ∈ f.evs ++ [v], ev.Below st.tags := by
  have hr := M.ctl
  rw [he, hc, CtlRel] at hr
  cases hr with
  | cons hv tail =>
    cases tail
    refine ⟨_, rfl, hv, ?_⟩
    intro ev hm
    rcases List.mem_append.mp hm with old | last
    · exact M.kontTags f (by rw [ek]; exact List.mem_cons_self ..) ev old
    · exact M.ctlTags ev (by rw [he]; exact last)

private theorem value_length {x : CoreE.Ctx} (hr : LRel (VAgree x) evs as) : evs.length = as.length := by
  induction hr with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem silent_pop :
    PopGoal (fun _ st => ∃ vs f k, st.ctl = .ret vs ∧ st.kont = f :: k ∧ silentFrame f) := by
  rintro cx ke T W eid es h σ st tr c fr vs y _ M hstack htr hstatus hstore hrun hn
    ⟨evs, f, k, he, ek, sil⟩
  obtain ⟨as, hc⟩ : ∃ as, c.ctl = .ret as := by
    have r := M.ctl
    rw [he] at r
    cases e : c.ctl <;> rw [e] at r <;> simp [CtlRel] at r
    exact ⟨_, rfl⟩
  obtain ⟨sf, sk, vf, hsk, rel, ok, A⟩ := pop_frame M hc ek sil hn
  obtain ⟨c', step, code⟩ := ret_step M.code hc hsk rel sil
  left
  rw [tE_quiet hrun (by simp [eventE, he]) (by simp [waitsE, he])]
  simp only [stepE, hrun, he]
  suffices ∃ vs', Match cx ke T W eid σ (retTo cx.p cx.e st evs) c' fr vs' ∧
      (retTo cx.p cx.e st evs).status = st.status ∧ (retTo cx.p cx.e st evs).store = st.store ∧
      μE (retTo cx.p cx.e st evs, tr) < μE (st, tr) by
    obtain ⟨vs', match', hs, hsto, hμ⟩ := this
    exact ⟨⟨htr.symm, hs.trans (hrun.trans hstatus.symm), hsto.trans hstore.symm,
      fun _ => ⟨c', fr, hstack, Or.inl ⟨σ, vs', match'⟩⟩⟩, hμ⟩
  cases step with
  | top _ eq => rw [hsk] at eq; contradiction
  | scopeRet _ eq | awaitRet _ eq | replaceRet _ eq | failRet _ eq =>
    rw [hsk] at eq
    cases eq
    cases f <;> contradiction
  | jumpDone _ eq | retDone _ eq =>
    rw [hsk] at eq
    cases eq
    cases f <;> simp only [FrameRel] at rel <;> try contradiction
    first | rw [rel.2.1] at sil | rw [rel.1] at sil
    contradiction
  | seqRet _ eq =>
    rw [hsk] at eq
    cases eq
    cases f <;> simp only [FrameRel] at rel <;> try contradiction
    cases rel
    simp only [retTo, ek, true_and]
    refine ⟨vf, ?_, ?_⟩
    · exact { A with
        code := code
        ctl := rfl
        todo := fun _ _ h => by cases h
        wellScoped := by intro _ e; cases e; exact ok
        ctlTags := by simp [Ctl.evs]
        kont := A.kont }
    · simp only [μE, he, ek, Ctl.sz, kontSz, CoreE.Frame.sz]
      omega
  | letRet hc' eq len =>
    rw [hsk] at eq
    cases eq
    cases f <;> simp only [FrameRel] at rel <;> try contradiction
    obtain ⟨rfl, rfl⟩ := rel
    have hr := M.ctl
    rw [he, hc', CtlRel] at hr
    have tags : ∀ ev ∈ evs, ev.Below st.tags := by simpa only [he, Ctl.evs] using M.ctlTags
    have lenE := len.trans (value_length hr).symm
    simp only [retTo, ek, beq_iff_eq.mpr lenE, ↓reduceIte, true_and]
    refine ⟨_, match_let A rfl ok hr len tags code, ?_⟩
    simp only [μE, he, ek, Ctl.sz, kontSz, CoreE.Frame.sz]
    omega
  | valuesNext hc' eq | opNext hc' eq | jumpNext hc' eq | retNext hc' eq =>
    rw [hsk] at eq
    cases eq
    cases f <;> simp only [FrameRel] at rel <;> try contradiction
    first
    | obtain ⟨rfl, rfl, hd⟩ := show _ ∧ _ ∧ _ from rel
    | obtain ⟨rfl, hd⟩ := rel
    obtain ⟨v, rfl, hv, tags⟩ := one_value M he hc' ek
    simp only [retTo, ek, true_and]
    simp only [FrameOk, Scope.scopeOks, except_bind_ok] at ok
    refine ⟨vf, ?_, ?_⟩
    · first
      | exact match_next A rfl code ok.1 ⟨rfl, append_value hd hv⟩ ok.2 tags rfl
      | exact match_next A rfl code ok.1 ⟨rfl, rfl, append_value hd hv⟩ ok.2 tags rfl
      | exact match_next A rfl code ok.2.1 ⟨rfl, rfl, append_value hd hv⟩ ⟨ok.1, ok.2.2⟩ tags rfl
    · simp only [μE, he, ek, Ctl.sz, kontSz, CoreE.Frame.sz, Expr.szs]
      omega
  | valuesDone hc' eq | opDone hc' eq =>
    rw [hsk] at eq
    cases eq
    cases f <;> simp only [FrameRel] at rel <;> try contradiction
    first
    | obtain ⟨rfl, rfl, hd⟩ := show _ ∧ _ ∧ _ from rel
    | obtain ⟨rfl, hd⟩ := rel
    obtain ⟨v, rfl, hv, tags⟩ := one_value M he hc' ek
    simp only [retTo, ek, true_and]
    refine ⟨vf, ?_, ?_⟩
    · exact { A with
        code := code
        ctl := by first | exact append_value hd hv | exact ⟨rfl, append_value hd hv⟩
        todo := fun _ _ h => by cases h
        wellScoped := by intro _ e; cases e
        ctlTags := tags
        kont := A.kont }
    · simp only [μE, he, ek, Ctl.sz, kontSz, CoreE.Frame.sz, Expr.szs]
      omega
  | _ => simp only [hc, reduceCtorEq] at *

private theorem impl_clean_ret {ss : List Stmt} {ed : Edge} (hi : Impl cx ke T W c ss ed)
    (hc : c.ctl = .clean [] (.ret as)) : Impl cx ke T W { c with ctl := .ret as } ss ed := by
  cases hi with
  | silent step more =>
    cases step with
    | cleanRet eq => rw [hc] at eq; cases eq; exact more
    | _ => simp only [hc, reduceCtorEq] at *
  | _ => simp [hc] at *

private theorem clean_ret : CaseGoal (fun _ st => ∃ vs, st.ctl = .clean [] (.ret vs)) := by
  rintro cx ke T W eid es h ⟨st, tr⟩ y _ ⟨htr, hst, hsto, hm⟩ hrun ⟨evs, he⟩
  simp only at hrun he htr hst hsto hm
  obtain ⟨c, fr, hstack, hm⟩ := hm hrun
  rcases hm with ⟨σ, vs, M⟩ | M
  case inr =>
    obtain ⟨_, _, _, _, _, _, hx, -⟩ := M.next
    rw [he] at hx; cases hx
  obtain ⟨as, hc, hr⟩ : ∃ as, c.ctl = .clean [] (.ret as) ∧
      LRel (VAgree (Match.ctx σ st c fr)) evs as := by
    have r := M.ctl
    rw [he] at r
    cases e : c.ctl <;> rw [e] at r <;> simp [CtlRel] at r
    rename_i todo next
    obtain ⟨rfl, hr⟩ := r
    cases next <;> simp [NextRel] at hr
    exact ⟨_, rfl, hr⟩
  obtain ⟨blk, hb, hi⟩ := codeAt_first M.code (by simp [hc]) (by simp [hc])
  left
  rw [tE_quiet hrun (by simp [eventE, he]) (by simp [waitsE, he])]
  simp only [stepE, hrun, he]
  rw [cleanE]
  refine ⟨⟨htr, hst, hsto, fun _ =>
    ⟨{ c with ctl := .ret as }, fr, hstack, Or.inl ⟨σ, vs, ?_⟩⟩⟩, ?_⟩
  · exact { M with
      code := Or.inl ⟨blk, hb, impl_clean_ret hi hc⟩
      ctl := hr
      todo := fun _ _ h => by cases h
      wellScoped := by intro _ e; cases e
      ctlTags := by simpa only [he, Ctl.evs] using M.ctlTags
      kont := by simpa only [KontOk, hc, Match.ctx] using M.kont }
  · simp [μE, he, Ctl.sz, Next.w]

/-- Silent pops, and a cleanup with nothing left before a return. -/
theorem step_silent_pop :
    PopGoal (fun _ st => ∃ vs f k, st.ctl = .ret vs ∧ st.kont = f :: k ∧ silentFrame f) ∧
      CaseGoal fun _ st => ∃ vs, st.ctl = .clean [] (.ret vs) := ⟨silent_pop, clean_ret⟩

end

end CoreE
