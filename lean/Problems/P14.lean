import Problems.Goals

namespace CoreE.Problems
open CoreK

variable {cx : LCx} {ke : Entry} {T : VarId → TyId} {W : Nat → Option Cfg} {eid : Nat}
  {σ : Nat → VarId} {st : State} {c : Cfg} {fr : CoreK.Frame} {vs : List EVar}
  {evs : List EV} {as : List Atom} {xs : List EVar}

private theorem bind_names {e : EEntry} {vs xs vs' : List EVar} (h : bindNames e vs xs = .ok vs') :
    vs' = vs ++ xs ∧ ∀ v ∈ xs, v.toNat < e.vars.size ∧ v ∉ vs := by
  unfold bindNames at h
  rw [except_bind_ok] at h
  obtain ⟨check, res⟩ := h
  constructor
  · split at res
    · exact (Except.ok.inj res).symm
    · cases res
  · clear res
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.forIn_cons] at check
      split at check
      · rename_i hx
        split at check
        · cases check
        · rename_i hn
          exact List.forall_mem_cons.mpr ⟨⟨hx, by simpa using hn⟩, ih check⟩
      · cases check

private theorem bind_tags {env : Array (Option EV)} {n : Nat}
    (htags : ∀ (i : Nat) (ev : EV) t, (env[i]?).join = some ev → ev.tag = some t → t < n)
    (hb : ∀ ev ∈ evs, ev.Below n) :
    ∀ (i : Nat) (ev : EV) t, ((EEnv.bind env xs evs)[i]?).join = some ev → ev.tag = some t → t < n := by
  induction xs generalizing env evs with
  | nil => exact htags
  | cons v xs ih =>
    cases evs with
    | nil => exact htags
    | cons ev evs =>
      rw [EEnv.bind]
      refine ih ?_ (fun w hw => hb w (List.mem_cons_of_mem ev hw))
      intro i w t he ht
      simp only [Array.getElem?_setIfInBounds] at he
      split at he
      · split at he
        · cases he
          exact hb ev (List.mem_cons_self ..) t ht
        · contradiction
      · exact htags i w t he ht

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

-- Only a successful static lookup needs a matching value. `hs` ensures the Core-E write fits.
private theorem agree_bind {x : CoreE.Ctx} {env : Array (Option EV)} {gam : Array (Option Atom)}
    (ha : Agree { x with envE := env } gam vs) (hr : LRel (VAgree x) evs as)
    (len : xs.length = as.length) (hs : ∀ v ∈ xs, v.toNat < env.size) :
    Agree { x with envE := EEnv.bind env xs evs } (bindG gam xs as) (vs ++ xs) := by
  induction hr generalizing xs env gam vs with
  | nil =>
    simp only [List.length_nil, List.length_eq_zero_iff] at len
    subst xs
    simpa [EEnv.bind, bindG] using ha
  | @cons ev a _ _ hva _ ih =>
    cases xs with
    | nil => simp at len
    | cons v xs =>
      have hv := hs v (List.mem_cons_self ..)
      rw [show vs ++ v :: xs = (vs ++ [v]) ++ xs by simp, EEnv.bind, bindG]
      refine ih ?_ (by simpa using len) (fun z hz => by simpa using hs z (List.mem_cons_of_mem v hz))
      intro z hz b hb
      by_cases he : z = v
      · subst z
        simp only [Array.getElem?_setIfInBounds, ↓reduceIte] at hb
        split at hb
        · cases hb
          exact ⟨ev, by simp [hv], hva⟩
        · contradiction
      · have ne : v.toNat ≠ z.toNat := fun e => he (UInt32.toNat_inj.mp e).symm
        simp only [Array.getElem?_setIfInBounds, ne, ↓reduceIte] at hb ⊢
        exact ha z (by simpa [he] using hz) b hb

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

private theorem append_value {x : CoreE.Ctx} {v : EV} {a : Atom}
    (r : LRel (VAgree x) evs as) (hva : VAgree x v a) :
    LRel (VAgree x) (evs ++ [v]) (as ++ [a]) := by
  induction r with
  | nil => exact .cons hva .nil
  | cons hv _ ih => exact .cons hv ih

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
    simp only [FrameOk, scopeOks, except_bind_ok] at ok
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

theorem p14 : SilentPopGoal := ⟨silent_pop, clean_ret⟩

end CoreE.Problems
