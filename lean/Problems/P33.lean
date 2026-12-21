import Problems.Goals

namespace CoreE.Problems
open CoreK

private theorem bind_ok {α β : Type} {m : GenM α} {k : α → GenM β} {s : GS} {out : β × GS}
    (h : (m >>= k) s = .ok out) :
    ∃ x t, m s = .ok (x, t) ∧ k x t = .ok out := by
  cases hm : m s with
  | error e => simp [bind, StateT.bind, hm, Except.bind] at h
  | ok p =>
    rcases p with ⟨x, t⟩
    exact ⟨x, t, rfl, by simpa [bind, StateT.bind, hm, Except.bind] using h⟩

private theorem open_ok {cx : LCx} {c : Cfg} {s t : GS} {good : Opened}
    (h : openBlock cx "ok" c [] s = .ok (good, t)) :
    good.block.toNat = s.blocks.size ∧
    ∃ blk, t = { s with blocks := s.blocks.push blk, outs := s.outs.push none, cfgs := s.cfgs.push none } := by
  unfold openBlock at h
  obtain ⟨b, u, hb, h⟩ := bind_ok h
  obtain ⟨hblock, rfl⟩ : good.block = b ∧ t = u := by
    cases hr : c.runCtx <;> simp only [List.mapM_nil, pure_bind, hr, typed] at h <;>
      cases h <;> exact ⟨rfl, rfl⟩
  rw [hblock]
  unfold reserve at hb
  obtain ⟨x, y, hget, hb'⟩ := bind_ok hb
  cases hget
  split at hb'
  · cases hb'
  next hlt =>
    cases hb'
    have hl := Nat.lt_trans (Nat.lt_of_not_ge hlt) noRef.toNat_lt_size
    exact ⟨UInt32.toNat_ofNat_of_lt hl, _, rfl⟩

private theorem set_ok {b : BlockId} {uses : List VarId} {body : List Stmt × Edge} {facts : List Fact}
    {s t : GS} {u : Unit} (h : setBlock b [] uses body facts s = .ok (u, t)) :
    ∃ blk, t = { s with blocks := s.blocks.set! b.toNat blk } ∧
      blk.params = #[] ∧ blk.stmts.toList = body.1 ∧ blk.edge = body.2 := by
  cases h
  exact ⟨_, rfl, rfl, List.toList_toArray, rfl⟩

theorem p33 : GenWrapGoal := by
  intro cx c o l as cs bads
  induction bads generalizing cs with
  | nil =>
    intro known run s ss ed s' _ hs _ h hcs
    simp at hcs
    subst cs
    cases h
    exact ⟨⟨⟨List.prefix_rfl, List.prefix_rfl, Nat.le_refl _, fun _ _ hr => hr⟩,
      List.prefix_rfl, List.prefix_rfl⟩, hs, fun _ _ => rfl, fun _ lo hi => by omega,
      fun _ _ _ hop => hop⟩
  | cons fb rest ih =>
    rcases fb with ⟨f, bad⟩
    intro known run s ss ed s' hctl hs hw h hcs
    rcases cs with _ | ⟨⟨g, k⟩, cs⟩
    · simp at hcs
    simp only [List.map_cons, List.cons.injEq] at hcs
    obtain ⟨hfg, hcs⟩ := hcs
    subst g

    rw [wrapChecks, need] at h
    split at h
    case isFalse => cases h
    rename_i hbt
    rw [pure_bind] at h
    obtain ⟨good, t, hg, h₁⟩ := bind_ok h
    obtain ⟨⟨ss₁, ed₁⟩, u, hi, h₂⟩ := bind_ok h₁
    obtain ⟨_, v, hset, h₃⟩ := bind_ok h₂
    obtain ⟨ok, w, hfresh, h₄⟩ := bind_ok h₃
    cases h₄

    -- The block reserved at s.blocks.size is in this call's Keep range, below the recursive call's.
    obtain ⟨hgood, old, ht⟩ := open_ok hg
    have ht_size : t.blocks.size = s.blocks.size + 1 := by simp [ht]
    have ht_ok : t.Ok := by
      subst t
      refine ⟨⟨hs.tys, by simp [hs.outs], by simp [hs.cfgs]⟩, ?_⟩
      intro b r hb
      apply hs.recs b r
      simp only [Array.getElem?_push] at hb
      split at hb
      · cases hb
      · exact hb
    have hwt : WF c t := hw.mono (by simp [ht]) (by omega)
    obtain ⟨hr, hu, houts, hcfgs, hop⟩ := ih cs _ run t _ _ u hctl ht_ok hwt hi hcs

    obtain ⟨blk, rfl, hp, hss, he⟩ := set_ok hset
    obtain ⟨_, hnum, hfinal⟩ := fresh_ok hfresh
    change ok.toNat = u.names.size at hnum
    have htu := hr.blocks
    have hsize : s'.blocks.size = u.blocks.size := by simp [hfinal]
    have hlt : good.block.toNat < u.blocks.size := by omega
    have hug : Grows u s' := by
      rw [hfinal]
      exact ⟨by simp, by simp, by simp, fun _ _ hb => hb⟩
    have hs' : s'.Ok := by
      rw [hfinal]
      refine ⟨⟨by simp [hu.tys], by simp [hu.outs], by simp [hu.cfgs]⟩, ?_⟩
      intro b r hb
      have ho := hu.recs b r hb
      refine ⟨?_, ho.nodup, ho.holds, ho.pos⟩
      intro x hx
      simpa using Nat.lt_succ_of_lt (ho.uses x hx)
    have hold : ∀ b, b < s.blocks.size → s'.outs[b]? = s.outs[b]? := by
      intro b hb
      simp only [hfinal, houts b (by omega), ht, Array.getElem?_push, hs.outs, ite_eq_right (Nat.ne_of_lt hb)]

    refine ⟨?_, hs', hold, ?_, ?_⟩
    · have htg := hr.toGrows.trans hug
      refine ⟨⟨by simpa [ht] using htg.names, by simpa [ht] using htg.tys, by omega, ?_⟩, ?_, ?_⟩
      · intro b r hb
        have hbo : b < s.outs.size := (Array.getElem?_eq_some_iff.mp hb).choose
        exact (hold b (by rwa [← hs.outs])).trans hb
      · obtain ⟨tail, htail⟩ := hr.blocksPre
        simp only [ht, Array.toList_push] at htail
        simp only [hfinal, Array.toList_set!, ← htail, List.append_assoc, hgood]
        rw [List.set_append_right _ _ (by simp)]
        exact List.prefix_append _ _
      · have hpre : s.cfgs.toList <+: t.cfgs.toList := by simp [ht]
        simpa only [hfinal] using hpre.trans hr.cfgsPre
    · intro b lo hi
      rw [hsize] at hi
      simp only [hfinal]
      by_cases hle : t.blocks.size ≤ b
      · exact hcfgs b hle hi
      · obtain ⟨tail, htail⟩ := hr.cfgsPre
        rw [← Array.getElem?_toList, ← htail, List.getElem?_append_left (by simp [ht_ok.cfgs]; omega),
          Array.getElem?_toList]
        simp only [ht, show b = s.blocks.size by omega, ← hs.cfgs, Array.getElem?_push_size]

    · intro sf hk hbad hrun
      have hsame : Same t.blocks.size u.blocks.size u s' := by
        intro b lo _
        have hne : good.block.toNat ≠ b := by omega
        simp [hfinal, hne]
      have hk' : Keep t u sf := hk.inner hug hsame (by omega) (by omega)
      have hwu : WF c u := hwt.mono hr.toGrows.names_le hr.blocks
      have htype : sf.T ok = cx.sig.findTy .bool := by
        rw [hk.toGrows.T_eq hs'.toSized (by simp [hfinal, hnum])]
        simp only [GS.T, hfinal, hnum, ← hu.tys, Array.getElem?_push_size, Option.getD_some]
      have hblk : sf.blocks[good.block.toNat]? = some blk := by
        rw [(hk.same _ (by omega) (by omega)).1, hfinal]
        exact Array.getElem?_setIfInBounds_self_of_lt hlt
      obtain ⟨r, hfail, hquiet, hparams, hwbad⟩ := hbad ((f, k), (f, bad)) (by simp)
      refine OpImpl.check hctl hfail hquiet (bne_iff_ne.mp hbt) (hwu.not_live hnum)
        htype hblk hp ?_ hparams hwbad
      rw [hss, he]
      exact hop sf hk' (fun fb hfb => hbad fb (List.mem_cons_of_mem _ hfb)) hrun

end CoreE.Problems
